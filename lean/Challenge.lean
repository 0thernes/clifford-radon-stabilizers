module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import CliffordRadon

/-!
# Statement-Only Challenge Definitions (`Challenge.lean`)

Exports the literal, statement-only `Prop` definitions for all 19 headline theorems
plus the master conjunction `AllCliffordRadonTheoremsStmt` (20 Palomar Comparator targets).
Contains zero proofs (`sorry`-free definitions only).
-/

@[expose] public section

namespace Challenge

open CliffordRadon

/-- **T1a (`p_mul_level_drop`)**: Scaling by prime `p` drops diagonal Clifford level by `p - 1`. -/
def T1aStmt : Prop :=
  ∀ {p ℓ K : Nat} (hp : IsPrime p), p - 1 ≤ K →
    ∀ {f : Vec p ℓ → QPhase}, InDiagClifford p ℓ hp.pos K f →
      InDiagClifford p ℓ hp.pos (K - (p - 1)) (fun x => QPhase.nsmul p (f x))

/-- **T1b (`orbit_sum_level_drop`)**: `p`-fold orbit sum drops diagonal Clifford level by `p - 1`. -/
def T1bStmt : Prop :=
  ∀ {p ℓ K : Nat} (hp : IsPrime p), p - 1 ≤ K →
    ∀ (v : Vec p ℓ) {f : Vec p ℓ → QPhase}, InDiagClifford p ℓ hp.pos K f →
      InDiagClifford p ℓ hp.pos (K - (p - 1)) (orbitSum hp.pos v f)

/-- **T1c (`hyperplane_radon_level_drop`)**: Hyperplane Radon transform drops level by `(p - 1)(ℓ - 1)`. -/
def T1cStmt : Prop :=
  ∀ {p ℓ K : Nat} (hp : IsPrime p), ℓ ≥ 1 → (p - 1) * (ℓ - 1) ≤ K →
    ∀ (w : Vec p ℓ) (j0 : Fin ℓ), (w j0).val ≠ 0 →
    ∀ {f : Vec p ℓ → QPhase}, InDiagClifford p ℓ hp.pos K f →
      InDiagClifford p 1 hp.pos (K - (p - 1) * (ℓ - 1)) (radonTransform hp.pos w f)

/-- **T1d (`cgk_lift_exists`)**: First-principles CGK lift exists for every `φ ∈ 𝒞_d^{(L), ℓ}`. -/
def T1dStmt : Prop :=
  ∀ {p ℓ L : Nat} (hp : IsPrime p), ℓ ≥ 1 →
    ∀ {φ : Vec p ℓ → QPhase}, InDiagClifford p ℓ hp.pos L φ →
      ∃ tilde_φ : Vec p ℓ → QPhase,
        InDiagClifford p ℓ hp.pos (L + (p - 1) * (ℓ - 1)) tilde_φ ∧
        ∀ x : Vec p ℓ, QPhase.EqMod1 (QPhase.nsmul (p ^ (ℓ - 1)) (tilde_φ x)) (φ x - φ (vecZero p ℓ hp.pos))

/-- **T2a (`radon_inversion_identity`)**: Exact finite-field projective Radon inversion identity. -/
def T2aStmt : Prop :=
  ∀ {p ℓ : Nat} (hp : IsPrime p), ℓ ≥ 1 →
    ∀ (tilde_φ : Vec p ℓ → QPhase) (x : Vec p ℓ),
      QPhase.EqMod1
        (QPhase.sumList (projDirs p ℓ) (fun w => radonTransform hp.pos w tilde_φ (fun _ => vecDot hp.pos w x)))
        (QPhase.nsmul (p ^ (ℓ - 1)) (tilde_φ x) +
         QPhase.nsmul ((p ^ (ℓ - 1) - 1) / (p - 1)) (QPhase.sumList (allVecs p ℓ) tilde_φ))

/-- **T2b (`conjecture_B5_eq119`)**: Universal resolution of Conjecture B.5 Eq. (119) with zero affine shifts. -/
def T2bStmt : Prop :=
  ∀ {p ℓ L : Nat} (hp : IsPrime p), ℓ ≥ 1 →
    ∀ {φ : Vec p ℓ → QPhase}, InDiagClifford p ℓ hp.pos L φ →
      let r := (p ^ ℓ - 1) / (p - 1) - ℓ
      ∃ (N : Fin r → Vec p ℓ)
        (f_std : Fin ℓ → Vec p 1 → QPhase)
        (f_anc : Fin r → Vec p 1 → QPhase),
        (∀ i : Fin ℓ, InDiagClifford p 1 hp.pos L (f_std i)) ∧
        (∀ b : Fin r, InDiagClifford p 1 hp.pos L (f_anc b)) ∧
        ∀ x : Vec p ℓ, QPhase.EqMod1 (φ x)
          (QPhase.sumList (List.finRange ℓ) (fun i => f_std i (fun _ => x i)) +
           QPhase.sumList (List.finRange r) (fun b => f_anc b (fun _ => vecDot hp.pos (N b) x)))

/-- **T2c (`conjecture_B5_eq118_abelian`)**: Universal abelian Eq. (118) on-site stabilizer lift. -/
def T2cStmt : Prop :=
  ∀ {p ℓ n1 k : Nat} (hp : IsPrime p), ℓ ≥ 1 → k ≥ 1 →
    ∀ {φ : Vec p ℓ → QPhase}, InDiagClifford p ℓ hp.pos (k + 1) φ →
    ∀ (M : Fin n1 → Vec p ℓ) (c : Vec p n1),
      let r := (p ^ ℓ - 1) / (p - 1) - ℓ
      let n := ℓ + n1 + r
      ∃ (N : Fin r → Vec p ℓ) (gens : List (OnSiteStabOp p n k hp.pos)),
        gens.length = n ∧
        ∀ {K : Type} (R : PhaseRing K),
          let ψ_lift : Vec p n → K := fun y =>
            if projMid y = matVecAffine hp.pos M c (projFirst y) ∧
               projLast y = matVecAffine hp.pos N (vecZero p r hp.pos) (projFirst y)
            then R.chi (φ (projFirst y))
            else R.zero
          (∀ g1 ∈ gens, ∀ g2 ∈ gens, ∀ ψ : Vec p n → K, ∀ y : Vec p n,
            g1.act R (g2.act R ψ) y = g2.act R (g1.act R ψ) y) ∧
          (∀ g ∈ gens, ∀ y : Vec p n, g.act R ψ_lift y = ψ_lift y) ∧
          (∀ ψ : Vec p n → K, (∀ g ∈ gens, ∀ y : Vec p n, g.act R ψ y = ψ y) →
            ∃ lam : K, ∀ y : Vec p n, ψ y = R.mul lam (ψ_lift y))

/-- **T3a (`qubit_ccz_wh_parity`)**: Qubit Walsh–Hadamard parity lower bound (`r_{ab}(C^{ℓ-1} Z) = 2^ℓ - 1 - ℓ`). -/
def T3aStmt : Prop :=
  ∀ (ℓ : Nat), ℓ ≥ 2 →
    ∀ (c0 : QPhase) (f : Vec 2 ℓ → Vec 2 1 → QPhase),
      (∀ w ∈ projDirs 2 ℓ, InDiagClifford 2 1 (by omega) ℓ (f w)) →
      (∀ x : Vec 2 ℓ,
        QPhase.EqMod1 (cczQubitPhase ℓ x)
          (c0 + QPhase.sumList (projDirs 2 ℓ) (fun w => f w (fun _ => vecDot (by omega) w x)))) →
      ∀ u ∈ projDirs 2 ℓ,
        QPhase.EqMod1 (QPhase.nsmul (2 ^ (ℓ - 1)) (f u (fun _ => ⟨1, by omega⟩) - f u (fun _ => ⟨0, by omega⟩)))
                      (QPhase.mkFrac 1 2 (by omega)) ∧
        ¬ QPhase.EqMod1 (f u (fun _ => ⟨1, by omega⟩)) (f u (fun _ => ⟨0, by omega⟩))

/-- **T3b (`nonabelian_ccz_6qudit`)**: Universal 6-qudit non-abelian level-2 stabilizer for `CCZ_p` (all primes `p`). -/
def T3bStmt : Prop :=
  ∀ {p : Nat} (hp : IsPrime p),
    ∃ (gens : List (OnSiteStabOp p 6 2 hp.pos)),
      gens.length = 6 ∧
      ∀ (K : Type) (R : PhaseRing K),
        let V6 : Vec p 6 → Prop := fun y =>
          (y ⟨3, by omega⟩).val = ((y ⟨1, by omega⟩).val + (y ⟨2, by omega⟩).val) % p ∧
          (y ⟨4, by omega⟩).val = ((y ⟨0, by omega⟩).val + (y ⟨2, by omega⟩).val) % p ∧
          (y ⟨5, by omega⟩).val = ((y ⟨0, by omega⟩).val + (y ⟨1, by omega⟩).val) % p
        let ψ_ccz : Vec p 6 → K := fun y =>
          if V6 y then R.chi (cczPhase hp.pos (fun i => y ⟨i.val, by omega⟩)) else R.zero
        (∀ g ∈ gens, ∀ y : Vec p 6, g.act R ψ_ccz y = ψ_ccz y) ∧
        (∀ ψ : Vec p 6 → K,
          (∀ g ∈ gens, ∀ y : Vec p 6, g.act R ψ y = ψ y) →
          ∃ lam : K, ∀ y : Vec p 6, ψ y = R.mul lam (ψ_ccz y)) ∧
        (∃ g1 ∈ gens, ∃ g2 ∈ gens, ∃ (ψ_test : Vec p 6 → K) (y_test : Vec p 6),
          R.one ≠ R.zero →
          g1.act R (g2.act R ψ_test) y_test ≠ g2.act R (g1.act R ψ_test) y_test)

/-- **T3c (`ccz_mod3_dft_collapse`)**: Modulo-3 phase transition positive branch (`p ≡ 1 (mod 3) ⇒ r_{ab} = 3`). -/
def T3cStmt : Prop :=
  ∀ {p : Nat} (hp : IsPrime p), p % 3 = 1 →
    ∃ (N : Fin 3 → Vec p 3) (f_std f_anc : Fin 3 → Vec p 1 → QPhase),
      (∀ i : Fin 3, InDiagClifford p 1 hp.pos 3 (f_std i)) ∧
      (∀ b : Fin 3, InDiagClifford p 1 hp.pos 3 (f_anc b)) ∧
      ∀ x : Vec p 3,
        QPhase.EqMod1 (cczPhase hp.pos x)
          (QPhase.sumList (List.finRange 3) (fun i => f_std i (fun _ => x i)) +
           QPhase.sumList (List.finRange 3) (fun b => f_anc b (fun _ => vecDot hp.pos (N b) x)))

/-- **T3d (`ccz_mod3_obstruction`)**: Modulo-3 phase transition negative branch (`p = 3 ∨ p ≡ 2 (mod 3) ⇒ r_{ab} ≥ 4`). -/
def T3dStmt : Prop :=
  ∀ {p : Nat} (hp : IsPrime p), (p = 3 ∨ p % 3 = 2) →
    ∀ (c0 : QPhase) (N : Fin 3 → Vec p 3) (f_std f_anc : Fin 3 → Vec p 1 → QPhase),
      (∀ i : Fin 3, InDiagClifford p 1 hp.pos 3 (f_std i)) →
      (∀ b : Fin 3, InDiagClifford p 1 hp.pos 3 (f_anc b)) →
      (∀ x : Vec p 3,
        QPhase.EqMod1 (cczPhase hp.pos x)
          (c0 + QPhase.sumList (List.finRange 3) (fun i => f_std i (fun _ => x i)) +
                QPhase.sumList (List.finRange 3) (fun b => f_anc b (fun _ => vecDot hp.pos (N b) x)))) →
      False

/-- **T3e (`ccz_four_ancilla_upper`)**: Universal 4-ancilla upper bound `r_{ab}(CCZ_p) ≤ 4` for ALL primes `p` (`p=2`, `p=3` over `ℤ/9ℤ`, and `p≥5`). -/
def T3eStmt : Prop :=
  ∀ {p : Nat} (hp : IsPrime p),
    ∃ (N : Fin 4 → Vec p 3) (f_std : Fin 3 → Vec p 1 → QPhase) (f_anc : Fin 4 → Vec p 1 → QPhase),
      (∀ i : Fin 3, InDiagClifford p 1 hp.pos 3 (f_std i)) ∧
      (∀ b : Fin 4, InDiagClifford p 1 hp.pos 3 (f_anc b)) ∧
      ∀ x : Vec p 3,
        QPhase.EqMod1 (cczPhase hp.pos x)
          (QPhase.sumList (List.finRange 3) (fun i => f_std i (fun _ => x i)) +
           QPhase.sumList (List.finRange 4) (fun b => f_anc b (fun _ => vecDot hp.pos (N b) x)))

/-- **T3f (`ccz_two_ancilla_impossible`)**: Universal 2-ancilla impossibility `r_{ab}(CCZ_p) ≥ 3` for ALL primes `p` (with arbitrary affine shifts). -/
def T3fStmt : Prop :=
  ∀ {p : Nat} (hp : IsPrime p)
    (c0 : QPhase) (N : Fin 2 → Vec p 3) (d : Fin 2 → Fin p)
    (f_std : Fin 3 → Vec p 1 → QPhase) (f_anc : Fin 2 → Vec p 1 → QPhase),
      (∀ i : Fin 3, InDiagClifford p 1 hp.pos 3 (f_std i)) →
      (∀ b : Fin 2, InDiagClifford p 1 hp.pos 3 (f_anc b)) →
      (∀ x : Vec p 3,
        QPhase.EqMod1 (cczPhase hp.pos x)
          (c0 + QPhase.sumList (List.finRange 3) (fun i => f_std i (fun _ => x i)) +
                QPhase.sumList (List.finRange 2) (fun b => f_anc b (fun _ =>
                  ⟨((vecDot hp.pos (N b) x).val + (d b).val) % p, Nat.mod_lt _ hp.pos⟩)))) →
      False

/-- **T3g (`ccz_mod3_obstruction_affine`)**: Affine-shift generalization of Theorem 3d for `p = 3 ∨ p ≡ 2 (mod 3)`. -/
def T3gStmt : Prop :=
  ∀ {p : Nat} (hp : IsPrime p), (p = 3 ∨ p % 3 = 2) →
    ∀ (c0 : QPhase) (N : Fin 3 → Vec p 3) (d : Fin 3 → Fin p)
      (f_std f_anc : Fin 3 → Vec p 1 → QPhase),
      (∀ i : Fin 3, InDiagClifford p 1 hp.pos 3 (f_std i)) →
      (∀ b : Fin 3, InDiagClifford p 1 hp.pos 3 (f_anc b)) →
      (∀ x : Vec p 3,
        QPhase.EqMod1 (cczPhase hp.pos x)
          (c0 + QPhase.sumList (List.finRange 3) (fun i => f_std i (fun _ => x i)) +
                QPhase.sumList (List.finRange 3) (fun b => f_anc b (fun _ =>
                  ⟨((vecDot hp.pos (N b) x).val + (d b).val) % p, Nat.mod_lt _ hp.pos⟩)))) →
      False

/-- **T4 (`tqd_canonical_exact_level`)**: Canonical Type-I TQD ground-state phase has exact level `p + 1`. -/
def T4Stmt : Prop :=
  ∀ {p : Nat} (hp : IsPrime p),
    InDiagClifford p 3 hp.pos (p + 1) (tqdTypeIPhase hp.pos) ∧
    ¬ InDiagClifford p 3 hp.pos p (tqdTypeIPhase hp.pos)

/-- **T5a (`exponent_p_collapse`)**: Universal exponent-`p` collapse of `X𝒞_d^{(k)}` operators for `k ≤ p - 1`. -/
def T5aStmt : Prop :=
  ∀ {K : Type} (R : PhaseRing K) {p N k : Nat} (hp : IsPrime p),
    k ≤ p - 1 → ∀ (α : QPhase) (v : Vec p N) (f : Vec p N → QPhase),
      InDiagClifford p N hp.pos k f →
      (∀ (ψ : Vec p N → K) (y : Vec p N),
        xcOpPow R hp.pos α v f p ψ y = R.mul (R.chi (QPhase.nsmul p α + orbitSum hp.pos v f (vecZero p N hp.pos))) (ψ y)) ∧
      ((∃ (ψ : Vec p N → K) (y0 : Vec p N), ψ y0 ≠ R.zero ∧ (∀ y, xcOpAct R hp.pos α v f ψ y = ψ y)) →
        ∀ (φ : Vec p N → K) (y : Vec p N), xcOpPow R hp.pos α v f p φ y = φ y)

/-- **T5b (`onsite_phase_stripping`)**: Exact on-site linear phase stripping for `k ≤ p - 1`. -/
def T5bStmt : Prop :=
  ∀ {p ℓ k : Nat} (hp : IsPrime p), k ≤ p - 1 →
    ∀ (φ : Vec p ℓ → QPhase), InDiagClifford p ℓ hp.pos (k + 1) φ →
      ∃ (c0 : QPhase) (c : Fin ℓ → QPhase),
        (∀ i : Fin ℓ, QPhase.EqMod1 (QPhase.nsmul (p * p) (c i)) 0) ∧
        ∀ x : Vec p ℓ,
          QPhase.EqMod1
            (QPhase.nsmul p (φ x - (c0 + QPhase.sumList (List.finRange ℓ) (fun i => QPhase.nsmul (x i).val (c i)))))
            0

/-- **T5c (`else_nayak_typeI_typeII_vanishing`)**: Vanishing of Else–Nayak Type-I & Type-II anomalies for `1 ≤ k ≤ p - 1`. -/
def T5cStmt : Prop :=
  ∀ {p N k : Nat} (hp : IsPrime p), k ≥ 1 → k ≤ p - 1 →
    ∀ (vg vh : Vec p N) (fg fh : Vec p N → QPhase),
      InDiagClifford p N hp.pos k fg → InDiagClifford p N hp.pos k fh →
      (∀ x y : Vec p N, QPhase.EqMod1 (orbitSum hp.pos vg fg x) (orbitSum hp.pos vg fg y)) ∧
      (InDiagClifford p N hp.pos (k - 1) (fun x => delta hp.pos vh fg x - delta hp.pos vg fh x)) ∧
      (QPhase.EqMod1 (delta hp.pos vh fg (vecZero p N hp.pos) - delta hp.pos vg fh (vecZero p N hp.pos)) 0 →
       ∀ (w x : Vec p N),
         QPhase.EqMod1 (orbitSum hp.pos w (fun y => delta hp.pos vh fg y - delta hp.pos vg fh y) x) 0)

/-- **T5d (`else_nayak_k_eq_p_saturation`)**: Sharp saturation of the 1D SPT carry symmetry at `k = p`. -/
def T5dStmt : Prop :=
  ∀ {p L : Nat} (hp : IsPrime p) (hL : L ≥ 2),
    let allOnes : Vec p L := fun _ => ⟨1, by have := hp.1; omega⟩
    (InDiagClifford p L hp.pos p (carrySegmentPhase hp.pos)) ∧
    (InDiagClifford p L hp.pos p (carryRingPhase hp.pos hL)) ∧
    (∀ x : Vec p L, QPhase.EqMod1 (orbitSum hp.pos allOnes (carryRingPhase hp.pos hL) x) 0) ∧
    (∀ x : Vec p L, QPhase.EqMod1 (orbitSum hp.pos allOnes (carrySegmentPhase hp.pos) x)
      (QPhase.mkFrac (((x ⟨L - 1, by omega⟩).val : Int) - ((x ⟨0, by omega⟩).val : Int)) p hp.pos)) ∧
    (∀ x0 : Fin p,
      ¬ QPhase.EqMod1 (QPhase.mkFrac (-((((x0.val + 1) % p : Nat) : Int)) - (-((x0.val : Int)))) p hp.pos) 0)

/-- **T6a (`radon_qgt_exact_covariance`)**: Exact QGT–covariance law and identically zero Berry curvature. -/
def T6aStmt : Prop :=
  ∀ {p ℓ : Nat} (hp : p > 0) (Φ_a Φ_b : Vec p ℓ → QPhase),
    QComplex.EqC (radonQGT hp Φ_a Φ_b) (QComplex.pureReal (unifCov hp Φ_a Φ_b))

/-- **T6b (`radon_qgt_psd`)**: Positive semidefiniteness of the Fubini–Study metric tensor. -/
def T6bStmt : Prop :=
  ∀ {p ℓ m : Nat} (hp : p > 0) (Φ : Fin m → Vec p ℓ → QPhase) (v : Fin m → QPhase),
    QPhase.Nonneg
      (QPhase.sumList (List.finRange m) (fun a =>
        QPhase.sumList (List.finRange m) (fun b =>
          QPhase.mul (QPhase.mul (v a) (v b)) (unifCov hp (Φ a) (Φ b)))))

/-- **T6c (`weyl_moment_lift_invariance`)**: Exact Weyl–Heisenberg `2α`-moment & Stabilizer Rényi Entropy invariance. -/
def T6cStmt : Prop :=
  ∀ {K M : Type} (R : MomentRing K M) {p ℓ m : Nat} (hp : p > 0)
    (A : Fin m → Vec p ℓ) (d : Vec p m) (ampPair : Vec p ℓ → Vec p ℓ → K),
    sumM R (allVecs p ℓ) (fun a1 =>
      sumM R (allVecs p m) (fun aAnc =>
        sumM R (allVecs p ℓ) (fun b1 =>
          sumM R (allVecs p m) (fun bAnc =>
            R.F (weylExpectLift R hp A d ampPair a1 aAnc b1 bAnc))))) =
    R.nsmulM (p ^ m)
      (sumM R (allVecs p ℓ) (fun a1 =>
        sumM R (allVecs p ℓ) (fun b1 =>
          R.F (weylExpectBase R hp ampPair a1 b1))))

/-- **Master Conjunction**: All 22 headline theorems of the Clifford–Radon Stabilizer Formalism. -/
def AllCliffordRadonTheoremsStmt : Prop :=
  T1aStmt ∧ T1bStmt ∧ T1cStmt ∧ T1dStmt ∧
  T2aStmt ∧ T2bStmt ∧ T2cStmt ∧
  T3aStmt ∧ T3bStmt ∧ T3cStmt ∧ T3dStmt ∧ T3eStmt ∧ T3fStmt ∧ T3gStmt ∧
  T4Stmt ∧
  T5aStmt ∧ T5bStmt ∧ T5cStmt ∧ T5dStmt ∧
  T6aStmt ∧ T6bStmt ∧ T6cStmt

end Challenge
