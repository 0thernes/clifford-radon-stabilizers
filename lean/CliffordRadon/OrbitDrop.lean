module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import CliffordRadon.Basic

/-!
# Theorem 1: The p-Adic Orbit-Sum & Hyperplane Radon Level-Drop Theorem (`CliffordRadon/OrbitDrop.lean`)

Proves the master algebraic engine driving the entire chain of theorems:
- **T1a (`p_mul_level_drop`)**: For every prime `p`, every `ℓ`, every `K ≥ p - 1`, and every
  `f ∈ 𝒞_d^{(K), ℓ}`, `p · f ∈ 𝒞_d^{(K - (p - 1)), ℓ}` (from first principles via `(1 + Δ_v)^p = 1`).
- **T1b (`orbit_sum_level_drop`)**: For every prime `p`, every `ℓ`, every `K ≥ p - 1`, every shift
  `v ∈ ℤ_p^ℓ`, and every `f ∈ 𝒞_d^{(K), ℓ}`, the `p`-fold orbit sum
  `(N_v f)(x) = ∑_{r=0}^{p-1} f(x + r v)` lies in `𝒞_d^{(K - (p - 1)), ℓ}`.
- **T1c (`hyperplane_radon_level_drop`)**: For every prime `p`, every `ℓ ≥ 1`, every
  `K ≥ (p - 1)(ℓ - 1)`, every nonzero direction `w ∈ ℤ_p^ℓ \ {0}`, and every `f ∈ 𝒞_d^{(K), ℓ}`,
  the single-qudit finite-field Radon transform
  `(R_w f)(u) = ∑_{y ∈ ℤ_p^ℓ : w · y = u} f(y)` lies in `𝒞_d^{(K - (p - 1)(ℓ - 1)), 1}`!
-/

@[expose] public section

namespace CliffordRadon

/-! ## 1. Exact Shift-Binomial Identity & Hockey-Stick Formula -/

/-- Hockey-stick identity: `∑_{k=0}^{n-1} binom k r = binom n (r + 1)`. -/
theorem sumNat_binom_hockey (n r : Nat) :
    sumNat n (fun k => binom k r) = binom n (r + 1) := by
  induction n with
  | zero => simp [sumNat, binom]
  | succ m ih =>
    simp only [sumNat, ih, binom]
    omega

/-- `f(x + k·v) ≡ ∑_{r=0}^{k} binom k r · (Δ_v^r f)(x) (mod 1)`. -/
theorem shift_eq_binom_iterDelta {p ℓ : Nat} (hp : p > 0) (v : Vec p ℓ)
    (f : Vec p ℓ → QPhase) (k : Nat) (x : Vec p ℓ) :
    QPhase.EqMod1 (f (vecAdd hp x (vecScale hp k v)))
      (QPhase.sumQ (k + 1) (fun r => QPhase.nsmul (binom k r) (iterDelta hp v r f x))) := by
  induction k generalizing x with
  | zero =>
    rw [vecScale_zero, vecAdd_zero]
    simp only [QPhase.sumQ, binom_zero, iterDelta]
    exact QPhase.eqMod1_symm (QPhase.eqMod1_trans (QPhase.eqMod1_zero_add _) (QPhase.eqMod1_one_zsmul _))
  | succ m ih =>
    have harg : vecAdd hp x (vecScale hp (m + 1) v) = vecAdd hp (vecAdd hp x v) (vecScale hp m v) := by
      rw [vecScale_succ, vecAdd_comm hp (vecScale hp m v) v, ← vecAdd_assoc]
    rw [harg]
    have hstep := ih (vecAdd hp x v)
    have hterm : ∀ r, r < m + 1 →
        QPhase.EqMod1 (QPhase.nsmul (binom m r) (iterDelta hp v r f (vecAdd hp x v)))
          (QPhase.nsmul (binom m r) (iterDelta hp v r f x) +
           QPhase.nsmul (binom m r) (iterDelta hp v (r + 1) f x)) := by
      intro r _
      have h1 : QPhase.EqMod1 (iterDelta hp v r f (vecAdd hp x v))
          (iterDelta hp v r f x + iterDelta hp v (r + 1) f x) := by
        change QPhase.EqMod1 (iterDelta hp v r f (vecAdd hp x v))
          (iterDelta hp v r f x + (iterDelta hp v r f (vecAdd hp x v) - iterDelta hp v r f x))
        exact QPhase.eqMod1_symm (QPhase.eqMod1_trans (QPhase.eqMod1_add_comm _ _)
          (QPhase.eqMod1_sub_add_cancel _ _))
      exact QPhase.eqMod1_trans (QPhase.eqMod1_zsmul_congr _ h1) (QPhase.eqMod1_zsmul_add _ _ _)
    have hsum1 := QPhase.eqMod1_trans hstep (QPhase.eqMod1_sumQ_congr hterm)
    have hsum2 := QPhase.eqMod1_trans hsum1 (QPhase.eqMod1_sumQ_add (m + 1) _ _)
    have hfirst : QPhase.EqMod1
        (QPhase.sumQ (m + 1) (fun r => QPhase.nsmul (binom m r) (iterDelta hp v r f x)))
        (QPhase.nsmul 1 (iterDelta hp v 0 f x) +
         QPhase.sumQ m (fun i => QPhase.nsmul (binom m (i + 1)) (iterDelta hp v (i + 1) f x))) := by
      have hs := QPhase.eqMod1_sumQ_succ_shift m (fun r => QPhase.nsmul (binom m r) (iterDelta hp v r f x))
      simpa only [binom_zero] using hs
    have hsecond : QPhase.EqMod1
        (QPhase.sumQ (m + 1) (fun r => QPhase.nsmul (binom m r) (iterDelta hp v (r + 1) f x)))
        (QPhase.sumQ m (fun i => QPhase.nsmul (binom m i) (iterDelta hp v (i + 1) f x)) +
         QPhase.nsmul 1 (iterDelta hp v (m + 1) f x)) := by
      simp only [QPhase.sumQ, binom_self]
      exact QPhase.eqMod1_refl _
    have hrhs : QPhase.EqMod1
        (QPhase.sumQ (m + 2) (fun r => QPhase.nsmul (binom (m + 1) r) (iterDelta hp v r f x)))
        (QPhase.nsmul 1 (iterDelta hp v 0 f x) +
         (QPhase.sumQ m (fun i => QPhase.nsmul (binom (m + 1) (i + 1)) (iterDelta hp v (i + 1) f x)) +
          QPhase.nsmul 1 (iterDelta hp v (m + 1) f x))) := by
      have hs := QPhase.eqMod1_sumQ_succ_shift (m + 1)
        (fun r => QPhase.nsmul (binom (m + 1) r) (iterDelta hp v r f x))
      simpa only [binom_zero, QPhase.sumQ, binom_self] using hs
    have hmid : QPhase.EqMod1
        (QPhase.sumQ m (fun i => QPhase.nsmul (binom m (i + 1)) (iterDelta hp v (i + 1) f x)) +
         QPhase.sumQ m (fun i => QPhase.nsmul (binom m i) (iterDelta hp v (i + 1) f x)))
        (QPhase.sumQ m (fun i => QPhase.nsmul (binom (m + 1) (i + 1)) (iterDelta hp v (i + 1) f x))) := by
      refine QPhase.eqMod1_trans (QPhase.eqMod1_symm (QPhase.eqMod1_sumQ_add m _ _)) ?_
      apply QPhase.eqMod1_sumQ_congr
      intro i _
      simp only [binom, QPhase.nsmul]
      have hadd := QPhase.eqMod1_symm (QPhase.eqMod1_add_zsmul (binom m (i + 1) : Int) (binom m i : Int)
        (iterDelta hp v (i + 1) f x))
      have hcast : ((binom m i + binom m (i + 1) : Nat) : Int) =
          (binom m (i + 1) : Int) + (binom m i : Int) := by omega
      rw [hcast]
      exact hadd
    refine QPhase.eqMod1_trans hsum2 ?_
    refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr hfirst hsecond) ?_
    have hreassoc : QPhase.EqMod1
        ((QPhase.nsmul 1 (iterDelta hp v 0 f x) +
          QPhase.sumQ m (fun i => QPhase.nsmul (binom m (i + 1)) (iterDelta hp v (i + 1) f x))) +
         (QPhase.sumQ m (fun i => QPhase.nsmul (binom m i) (iterDelta hp v (i + 1) f x)) +
          QPhase.nsmul 1 (iterDelta hp v (m + 1) f x)))
        (QPhase.nsmul 1 (iterDelta hp v 0 f x) +
         ((QPhase.sumQ m (fun i => QPhase.nsmul (binom m (i + 1)) (iterDelta hp v (i + 1) f x)) +
           QPhase.sumQ m (fun i => QPhase.nsmul (binom m i) (iterDelta hp v (i + 1) f x))) +
          QPhase.nsmul 1 (iterDelta hp v (m + 1) f x))) := by
      refine QPhase.eqMod1_trans (QPhase.eqMod1_add_assoc _ _ _) ?_
      exact QPhase.eqMod1_add_congr (QPhase.eqMod1_refl _) (QPhase.eqMod1_symm (QPhase.eqMod1_add_assoc _ _ _))
    refine QPhase.eqMod1_trans hreassoc ?_
    refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (QPhase.eqMod1_refl _)
      (QPhase.eqMod1_add_congr hmid (QPhase.eqMod1_refl _))) ?_
    exact QPhase.eqMod1_symm hrhs

/-- Key vanishing identity: `∑_{r=1}^{p} binom p r · (Δ_v^r f)(x) ≡ 0 (mod 1)`. -/
theorem sum_binom_p_iterDelta_zero {p ℓ : Nat} (hp : p > 0) (v : Vec p ℓ)
    (f : Vec p ℓ → QPhase) (x : Vec p ℓ) :
    QPhase.EqMod1 (QPhase.sumQ p (fun i => QPhase.nsmul (binom p (i + 1)) (iterDelta hp v (i + 1) f x))) 0 := by
  have h1 := shift_eq_binom_iterDelta hp v f p x
  rw [vecScale_p, vecAdd_zero] at h1
  have h2 := QPhase.eqMod1_sumQ_succ_shift p (fun r => QPhase.nsmul (binom p r) (iterDelta hp v r f x))
  have h3 := QPhase.eqMod1_trans h1 h2
  simp only [binom_zero, iterDelta] at h3
  have h4 := QPhase.eqMod1_trans h3 (QPhase.eqMod1_add_congr (QPhase.eqMod1_one_zsmul (f x)) (QPhase.eqMod1_refl _))
  have h5 := QPhase.eqMod1_sub_congr (QPhase.eqMod1_symm h4) (QPhase.eqMod1_refl (f x))
  have h6 : QPhase.EqMod1 ((f x + QPhase.sumQ p (fun i => QPhase.nsmul (binom p (i + 1)) (iterDelta hp v (i + 1) f x))) - f x)
      (QPhase.sumQ p (fun i => QPhase.nsmul (binom p (i + 1)) (iterDelta hp v (i + 1) f x))) := by
    exact QPhase.eqMod1_trans (QPhase.eqMod1_sub_congr (QPhase.eqMod1_add_comm _ _) (QPhase.eqMod1_refl _))
      (QPhase.eqMod1_add_sub_cancel _ _)
  exact QPhase.eqMod1_trans (QPhase.eqMod1_symm h6) (QPhase.eqMod1_trans h5 (QPhase.eqMod1_sub_self (f x)))

/-- Exact identity isolating `p · Δ_v f`. -/
theorem p_mul_delta_identity {p ℓ : Nat} (hp : IsPrime p) (v : Vec p ℓ)
    (f : Vec p ℓ → QPhase) (x : Vec p ℓ) :
    QPhase.EqMod1
      (QPhase.nsmul p (delta hp.pos v f x) +
       QPhase.sumQ (p - 2) (fun j => QPhase.nsmul (binom p (j + 2)) (iterDelta hp.pos v (j + 2) f x)) +
       iterDelta hp.pos v p f x) 0 := by
  have hz := sum_binom_p_iterDelta_zero hp.pos v f x
  let g : Nat → QPhase := fun i => QPhase.nsmul (binom p (i + 1)) (iterDelta hp.pos v (i + 1) f x)
  have hsplit : QPhase.EqMod1 (QPhase.sumQ p g)
      (g 0 + (QPhase.sumQ (p - 2) (fun j => g (j + 1)) + g (p - 1))) := by
    have hp1 : (p - 1) + 1 = p := by have := hp.1; omega
    have hp12 : (p - 2) + 1 = p - 1 := by have := hp.1; omega
    have hs := QPhase.eqMod1_sumQ_succ_shift (p - 1) g
    rw [hp1] at hs
    refine QPhase.eqMod1_trans hs ?_
    apply QPhase.eqMod1_add_congr (QPhase.eqMod1_refl _)
    have htail : QPhase.sumQ (p - 1) (fun j => g (j + 1)) =
        QPhase.sumQ (p - 2) (fun j => g (j + 1)) + g (p - 1) := by
      have h1 : QPhase.sumQ ((p - 2) + 1) (fun j => g (j + 1)) =
          QPhase.sumQ (p - 2) (fun j => g (j + 1)) + g ((p - 2) + 1) := rfl
      rw [hp12] at h1
      exact h1
    rw [htail]
    exact QPhase.eqMod1_refl _
  have hg0 : QPhase.EqMod1 (g 0) (QPhase.nsmul p (delta hp.pos v f x)) := by
    simp only [g, Nat.zero_add, binom_one, iterDelta]
    exact QPhase.eqMod1_refl _
  have hgp : QPhase.EqMod1 (g (p - 1)) (iterDelta hp.pos v p f x) := by
    simp only [g]
    have hp1 : (p - 1) + 1 = p := by have := hp.1; omega
    rw [hp1, binom_self]
    exact QPhase.eqMod1_one_zsmul _
  have hall : QPhase.EqMod1
      (QPhase.nsmul p (delta hp.pos v f x) +
       QPhase.sumQ (p - 2) (fun j => QPhase.nsmul (binom p (j + 2)) (iterDelta hp.pos v (j + 2) f x)) +
       iterDelta hp.pos v p f x)
      (g 0 + (QPhase.sumQ (p - 2) (fun j => g (j + 1)) + g (p - 1))) :=
    QPhase.eqMod1_trans
      (QPhase.eqMod1_add_assoc _ _ _)
      (QPhase.eqMod1_add_congr (QPhase.eqMod1_symm hg0)
        (QPhase.eqMod1_add_congr (QPhase.eqMod1_refl _) (QPhase.eqMod1_symm hgp)))
  exact QPhase.eqMod1_trans hall (QPhase.eqMod1_trans (QPhase.eqMod1_symm hsplit) hz)

/-- For `f ∈ 𝒞_d^{(K), ℓ}`, every `(K + 1)`-fold discrete difference vanishes mod `1`. -/
theorem iterDelta_zero_of_gt {p ℓ K r : Nat} {hp : p > 0} (v : Vec p ℓ) {f : Vec p ℓ → QPhase}
    (hr : K < r) (hf : InDiagClifford p ℓ hp K f) (x : Vec p ℓ) :
    QPhase.EqMod1 (iterDelta hp v r f x) 0 := by
  have hK1 : ∀ y, QPhase.EqMod1 (iterDelta hp v (K + 1) f y) 0 := by
    intro y
    have h0 : InDiagClifford p ℓ hp 0 (iterDelta hp v K f) := by
      simpa only [Nat.sub_self] using inDiagClifford_iterDelta v (Nat.le_refl K) hf
    change QPhase.EqMod1 (iterDelta hp v K f (vecAdd hp y v) - iterDelta hp v K f y) 0
    rw [QPhase.eqMod1_sub_zero_iff]
    exact h0 _ _
  have hstep : ∀ m y, QPhase.EqMod1 (iterDelta hp v (K + 1 + m) f y) 0 := by
    intro m
    induction m with
    | zero => exact hK1
    | succ k ih =>
      intro y
      have hrew : K + 1 + (k + 1) = (K + 1 + k) + 1 := by omega
      rw [hrew]
      change QPhase.EqMod1 (iterDelta hp v (K + 1 + k) f (vecAdd hp y v) -
                            iterDelta hp v (K + 1 + k) f y) 0
      rw [QPhase.eqMod1_sub_zero_iff]
      exact QPhase.eqMod1_trans (ih _) (QPhase.eqMod1_symm (ih _))
  have hrew2 : r = K + 1 + (r - (K + 1)) := by omega
  rw [hrew2]
  exact hstep (r - (K + 1)) x

/-! ## 2. Theorem 1a: Exact p-Scaling Level Drop (`p_mul_level_drop`) -/

/-- Auxiliary base lemma: if `f ∈ 𝒞_d^{(K), ℓ}` with `K ≤ p - 1`, then `p · Δ_v f ≡ 0 (mod 1)`. -/
theorem p_mul_delta_zero_of_le {p ℓ K : Nat} (hp : IsPrime p) (hK : K ≤ p - 1)
    {f : Vec p ℓ → QPhase} (hf : InDiagClifford p ℓ hp.pos K f) (v x : Vec p ℓ) :
    QPhase.EqMod1 (QPhase.nsmul p (delta hp.pos v f x)) 0 := by
  suffices hstrong : ∀ m K, K ≤ m → K ≤ p - 1 → ∀ (f : Vec p ℓ → QPhase),
      InDiagClifford p ℓ hp.pos K f → QPhase.EqMod1 (QPhase.nsmul p (delta hp.pos v f x)) 0 by
    exact hstrong K K (Nat.le_refl K) hK f hf
  intro m
  induction m with
  | zero =>
    intro K hK0 _ f hf0
    have hKeq : K = 0 := by omega
    subst hKeq
    have hd0 : QPhase.EqMod1 (delta hp.pos v f x) 0 := by
      dsimp only [delta]
      rw [QPhase.eqMod1_sub_zero_iff]
      exact hf0 _ _
    exact QPhase.eqMod1_trans (QPhase.eqMod1_zsmul_congr (p : Int) hd0)
      (QPhase.eqMod1_of_eqQ (by change ((p : Int) * 0) * (1 : Int) = 0 * (1 : Int); grind))
  | succ m ih =>
    intro K hKm hKp f hfK
    have hid := p_mul_delta_identity hp v f x
    have ht3 : QPhase.EqMod1 (iterDelta hp.pos v p f x) 0 :=
      iterDelta_zero_of_gt v (by have := hp.1; omega) hfK x
    have ht2 : QPhase.EqMod1
        (QPhase.sumQ (p - 2) (fun j => QPhase.nsmul (binom p (j + 2)) (iterDelta hp.pos v (j + 2) f x))) 0 := by
      refine QPhase.eqMod1_trans (QPhase.eqMod1_sumQ_congr ?_) (QPhase.eqMod1_sumQ_zero (p - 2))
      intro j hj
      have hdvd : p ∣ binom p (j + 2) := hp.dvd_binom (by omega) (by omega)
      obtain ⟨q, hq⟩ := hdvd
      rw [hq]
      have hfac : QPhase.EqMod1 (QPhase.nsmul (p * q) (iterDelta hp.pos v (j + 2) f x))
          (QPhase.zsmul (q : Int) (QPhase.nsmul p (delta hp.pos v (iterDelta hp.pos v (j + 1) f) x))) := by
        simp only [QPhase.nsmul, iterDelta]
        rw [Nat.mul_comm p q, Int.natCast_mul]
        exact QPhase.eqMod1_mul_zsmul (q : Int) (p : Int) _
      refine QPhase.eqMod1_trans hfac ?_
      by_cases hle : j + 1 ≤ K
      · have hsub : InDiagClifford p ℓ hp.pos (K - (j + 1)) (iterDelta hp.pos v (j + 1) f) :=
          inDiagClifford_iterDelta v hle hfK
        have hzero := ih (K - (j + 1)) (by omega) (by omega) _ hsub
        exact QPhase.eqMod1_trans (QPhase.eqMod1_zsmul_congr _ hzero)
          (QPhase.eqMod1_of_eqQ (by change ((q : Int) * 0) * (1 : Int) = 0 * (1 : Int); grind))
      · have hzero : QPhase.EqMod1 (delta hp.pos v (iterDelta hp.pos v (j + 1) f) x) 0 := by
          change QPhase.EqMod1 (iterDelta hp.pos v (j + 2) f x) 0
          exact iterDelta_zero_of_gt v (by omega) hfK x
        have hz1 : QPhase.EqMod1 (QPhase.nsmul p (delta hp.pos v (iterDelta hp.pos v (j + 1) f) x)) 0 :=
          QPhase.eqMod1_trans (QPhase.eqMod1_zsmul_congr (p : Int) hzero)
            (QPhase.eqMod1_of_eqQ (by change ((p : Int) * 0) * (1 : Int) = 0 * (1 : Int); grind))
        exact QPhase.eqMod1_trans (QPhase.eqMod1_zsmul_congr (q : Int) hz1)
          (QPhase.eqMod1_of_eqQ (by change ((q : Int) * 0) * (1 : Int) = 0 * (1 : Int); grind))
    have hsum_eq : QPhase.EqMod1
        (QPhase.nsmul p (delta hp.pos v f x) +
         QPhase.sumQ (p - 2) (fun j => QPhase.nsmul (binom p (j + 2)) (iterDelta hp.pos v (j + 2) f x)) +
         iterDelta hp.pos v p f x)
        (QPhase.nsmul p (delta hp.pos v f x)) := by
      refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (QPhase.eqMod1_add_congr (QPhase.eqMod1_refl _) ht2) ht3) ?_
      exact QPhase.eqMod1_trans (QPhase.eqMod1_add_zero _) (QPhase.eqMod1_add_zero _)
    exact QPhase.eqMod1_trans (QPhase.eqMod1_symm hsum_eq) hid

/--
**Theorem 1a (`p_mul_level_drop`)**:
For every prime `p`, every `ℓ`, every `K ≥ p - 1`, and every `f ∈ 𝒞_d^{(K), ℓ}`,
`p · f ∈ 𝒞_d^{(K - (p - 1)), ℓ}`.
-/
theorem p_mul_level_drop {p ℓ K : Nat} (hp : IsPrime p) (hK : p - 1 ≤ K)
    {f : Vec p ℓ → QPhase} (hf : InDiagClifford p ℓ hp.pos K f) :
    InDiagClifford p ℓ hp.pos (K - (p - 1)) (fun x => QPhase.nsmul p (f x)) := by
  obtain ⟨d, rfl⟩ : ∃ d, K = (p - 1) + d := ⟨K - (p - 1), by omega⟩
  clear hK
  rw [Nat.add_sub_cancel_left]
  induction d generalizing f with
  | zero =>
    intro x y
    let v : Vec p ℓ := vecSub hp.pos x y
    have hxy : vecAdd hp.pos y v = x := by
      funext i; apply Fin.ext
      simp only [vecAdd, vecSub, v]
      have hy : (y i).val < p := (y i).isLt
      have hx : (x i).val < p := (x i).isLt
      rw [Nat.add_mod_mod]
      have hrew : (y i).val + ((x i).val + p - (y i).val) = (x i).val + p := by omega
      rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    have h0 := p_mul_delta_zero_of_le hp (Nat.le_refl (p - 1)) hf v y
    unfold delta at h0
    rw [hxy] at h0
    have hsub := QPhase.eqMod1_trans (QPhase.eqMod1_symm (QPhase.eqMod1_zsmul_sub (p : Int) (f x) (f y))) h0
    exact (QPhase.eqMod1_sub_zero_iff _ _).mp hsub
  | succ m ih =>
    intro v
    have hcomm : FunEqMod1 (fun x => QPhase.nsmul p (delta hp.pos v f x))
                           (delta hp.pos v (fun x => QPhase.nsmul p (f x))) := by
      intro x; dsimp only [delta, QPhase.nsmul]
      exact QPhase.eqMod1_zsmul_sub (p : Int) _ _
    exact inDiagClifford_congr hcomm (ih (hf v))

/-! ## 3. Theorem 1b: Exact p-Fold Orbit-Sum Level Drop (`orbit_sum_level_drop`) -/

/-- Exact `p`-fold orbit sum `(N_v f)(x) := ∑_{k=0}^{p-1} f(x + k·v)`. -/
def orbitSum {p ℓ : Nat} (hp : p > 0) (v : Vec p ℓ) (f : Vec p ℓ → QPhase) (x : Vec p ℓ) : QPhase :=
  QPhase.sumQ p (fun k => f (vecAdd hp x (vecScale hp k v)))

/-- Exact binomial expansion of the orbit sum:
`(N_v f)(x) ≡ ∑_{r=0}^{p-1} binom p (r + 1) · (Δ_v^r f)(x) (mod 1)`. -/
theorem orbitSum_eq_binom_iterDelta {p ℓ : Nat} (hp : p > 0) (v : Vec p ℓ)
    (f : Vec p ℓ → QPhase) (x : Vec p ℓ) :
    QPhase.EqMod1 (orbitSum hp v f x)
      (QPhase.sumQ p (fun r => QPhase.nsmul (binom p (r + 1)) (iterDelta hp v r f x))) := by
  unfold orbitSum
  have h1 : QPhase.EqMod1
      (QPhase.sumQ p (fun k => f (vecAdd hp x (vecScale hp k v))))
      (QPhase.sumQ p (fun k => QPhase.sumQ p (fun r => QPhase.nsmul (binom k r) (iterDelta hp v r f x)))) := by
    apply QPhase.eqMod1_sumQ_congr
    intro k hk
    refine QPhase.eqMod1_trans (shift_eq_binom_iterDelta hp v f k x) ?_
    have hpad : ∀ m, k + 1 ≤ m →
        QPhase.EqMod1
          (QPhase.sumQ (k + 1) (fun r => QPhase.nsmul (binom k r) (iterDelta hp v r f x)))
          (QPhase.sumQ m (fun r => QPhase.nsmul (binom k r) (iterDelta hp v r f x))) := by
      intro m hm
      induction m with
      | zero => omega
      | succ n ihn =>
        by_cases hkn : k + 1 = n + 1
        · rw [hkn]; exact QPhase.eqMod1_refl _
        · have hle : k + 1 ≤ n := by omega
          simp only [QPhase.sumQ]
          have hbg : binom k n = 0 := binom_gt (by omega)
          rw [hbg]
          exact QPhase.eqMod1_trans (ihn hle)
            (QPhase.eqMod1_symm (QPhase.eqMod1_trans
              (QPhase.eqMod1_add_congr (QPhase.eqMod1_refl _) (QPhase.eqMod1_zero_zsmul _))
              (QPhase.eqMod1_add_zero _)))
    exact hpad p (by omega)
  have h2 := QPhase.eqMod1_sumQ_comm p p (fun k r => QPhase.nsmul (binom k r) (iterDelta hp v r f x))
  refine QPhase.eqMod1_trans h1 (QPhase.eqMod1_trans h2 ?_)
  apply QPhase.eqMod1_sumQ_congr
  intro r _
  have hlin : ∀ n (a : QPhase),
      QPhase.EqMod1 (QPhase.sumQ n (fun k => QPhase.nsmul (binom k r) a))
                    (QPhase.nsmul (sumNat n (fun k => binom k r)) a) := by
    intro n a
    induction n with
    | zero => exact QPhase.eqMod1_symm (QPhase.eqMod1_zero_zsmul a)
    | succ m ihm =>
      simp only [QPhase.sumQ, sumNat, QPhase.nsmul]
      refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr ihm (QPhase.eqMod1_refl _)) ?_
      rw [Int.natCast_add]
      exact QPhase.eqMod1_symm (QPhase.eqMod1_add_zsmul _ _ a)
  rw [← sumNat_binom_hockey p r]
  exact hlin p _

/--
**Theorem 1b (`orbit_sum_level_drop`)**:
For every prime `p`, every `ℓ`, every `K ≥ p - 1`, every shift `v ∈ ℤ_p^ℓ`, and every
`f ∈ 𝒞_d^{(K), ℓ}`, the orbit sum `N_v f` drops Clifford-hierarchy level by `p - 1`:
`N_v f ∈ 𝒞_d^{(K - (p - 1)), ℓ}`.
-/
theorem orbit_sum_level_drop {p ℓ K : Nat} (hp : IsPrime p) (hK : p - 1 ≤ K)
    (v : Vec p ℓ) {f : Vec p ℓ → QPhase} (hf : InDiagClifford p ℓ hp.pos K f) :
    InDiagClifford p ℓ hp.pos (K - (p - 1)) (orbitSum hp.pos v f) := by
  refine inDiagClifford_congr (funEqMod1_symm (fun x => orbitSum_eq_binom_iterDelta hp.pos v f x)) ?_
  apply inDiagClifford_sumQ
  intro r hr
  by_cases hrp : r = p - 1
  · rw [hrp]
    have hp1 : (p - 1) + 1 = p := by have := hp.1; omega
    rw [hp1, binom_self]
    refine inDiagClifford_congr (fun x => QPhase.eqMod1_symm (QPhase.eqMod1_one_zsmul _)) ?_
    exact inDiagClifford_iterDelta v hK hf
  · have hdvd : p ∣ binom p (r + 1) := hp.dvd_binom (by omega) (by omega)
    obtain ⟨q, hq⟩ := hdvd
    have hrew : FunEqMod1
        (fun x => QPhase.zsmul (q : Int) (QPhase.nsmul p (iterDelta hp.pos v r f x)))
        (fun x => QPhase.nsmul (binom p (r + 1)) (iterDelta hp.pos v r f x)) := by
      intro x; rw [hq]; simp only [QPhase.nsmul]
      rw [Nat.mul_comm p q, Int.natCast_mul]
      exact QPhase.eqMod1_symm (QPhase.eqMod1_mul_zsmul (q : Int) (p : Int) _)
    refine inDiagClifford_congr hrew ?_
    apply inDiagClifford_zsmul (q : Int)
    have hcomm : FunEqMod1 (iterDelta hp.pos v r (fun x => QPhase.nsmul p (f x)))
                           (fun x => QPhase.nsmul p (iterDelta hp.pos v r f x)) := by
      clear q hq hrew hrp hr
      induction r with
      | zero => exact funEqMod1_refl _
      | succ m ihm =>
        intro x
        simp only [iterDelta]
        have h1 := delta_congr hp.pos v ihm x
        have h2 : QPhase.EqMod1 (delta hp.pos v (fun y => QPhase.nsmul p (iterDelta hp.pos v m f y)) x)
                                (QPhase.nsmul p (delta hp.pos v (iterDelta hp.pos v m f) x)) := by
          dsimp only [delta, QPhase.nsmul]
          exact QPhase.eqMod1_symm (QPhase.eqMod1_zsmul_sub (p : Int) _ _)
        exact QPhase.eqMod1_trans h1 h2
    refine inDiagClifford_congr hcomm ?_
    have hpf : InDiagClifford p ℓ hp.pos (K - (p - 1)) (fun x => QPhase.nsmul p (f x)) :=
      p_mul_level_drop hp hK hf
    by_cases hrle : r ≤ K - (p - 1)
    · exact inDiagClifford_mono_le (by omega) (inDiagClifford_iterDelta v hrle hpf)
    · refine inDiagClifford_congr (fun x => QPhase.eqMod1_symm (iterDelta_zero_of_gt v (by omega) hpf x)) ?_
      exact inDiagClifford_zero_fun hp.pos

/-! ## 4. Exact Enumeration of `Vec p ℓ`, Permutation Invariance & Theorem 1c (`hyperplane_radon_level_drop`) -/

/-- Canonical list of all `p` elements of `Fin p`. -/
def allFin (p : Nat) : List (Fin p) := List.finRange p

/-- Canonical enumeration of all `p^ℓ` vectors in `Vec p ℓ := Fin ℓ → Fin p`. -/
def allVecs (p : Nat) : (ℓ : Nat) → List (Vec p ℓ)
  | 0 => [fun i => Fin.elim0 i]
  | m + 1 =>
    (allFin p).flatMap (fun a =>
      (allVecs p m).map (fun rest =>
        fun i : Fin (m + 1) =>
          if h : i.val = 0 then a else rest ⟨i.val - 1, by omega⟩))

theorem length_allVecs (p ℓ : Nat) : (allVecs p ℓ).length = p ^ ℓ := by
  induction ℓ with
  | zero => simp [allVecs]
  | succ m ih =>
    simp only [allVecs, allFin, List.length_flatMap, List.length_map, ih]
    have hsum : ∀ (xs : List (Fin p)) (c : Nat), (xs.map (fun _ => c)).sum = xs.length * c := by
      intro xs c
      induction xs with
      | nil => simp
      | cons _ rest ihr => simp [ihr, Nat.add_mul, Nat.one_mul]; omega
    rw [hsum, List.length_finRange, Nat.pow_succ, Nat.mul_comm]

theorem mem_allVecs {p ℓ : Nat} (x : Vec p ℓ) : x ∈ allVecs p ℓ := by
  induction ℓ with
  | zero =>
    simp only [allVecs, List.mem_singleton]
    funext i; exact Fin.elim0 i
  | succ m ih =>
    simp only [allVecs, List.mem_flatMap, List.mem_map]
    refine ⟨x ⟨0, by omega⟩, List.mem_finRange _, fun j => x ⟨j.val + 1, by omega⟩, ih _, ?_⟩
    funext i
    by_cases hi : i.val = 0
    · simp only [hi, ↓reduceDIte]
      congr 1; apply Fin.ext; exact hi.symm
    · simp only [hi, ↓reduceDIte]
      have hsub : i.val - 1 + 1 = i.val := by omega
      have hfin : (⟨i.val - 1 + 1, by omega⟩ : Fin (m + 1)) = i := Fin.ext hsub
      exact congrArg x hfin

/-- Helper: `Nodup` for `flatMap` when each bucket is `Nodup` and distinct buckets are disjoint. -/
theorem nodup_flatMap_aux {α β : Type} {xs : List α} {f : α → List β}
    (hxs : xs.Nodup)
    (hmem : ∀ a ∈ xs, (f a).Nodup)
    (hdisj : ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → ∀ y, y ∈ f a → y ∉ f b) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons]
    have ha_not : a ∉ rest := (List.nodup_cons.mp hxs).1
    have hrest_nd : rest.Nodup := (List.nodup_cons.mp hxs).2
    rw [List.nodup_append]
    refine ⟨hmem a List.mem_cons_self, ih hrest_nd
      (fun b hb => hmem b (List.mem_cons_of_mem a hb))
      (fun b hb c hc hbc => hdisj b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc) hbc), ?_⟩
    intro y hya z hzr hyz
    subst hyz
    rw [List.mem_flatMap] at hzr
    obtain ⟨b, hb, hyb⟩ := hzr
    have hab : a ≠ b := fun h => ha_not (h ▸ hb)
    exact hdisj a List.mem_cons_self b (List.mem_cons_of_mem a hb) hab y hya hyb

/-- Helper: `filter` preserves `Nodup`. -/
theorem nodup_filter_aux {α : Type} {xs : List α} (P : α → Bool) (hxs : xs.Nodup) :
    (xs.filter P).Nodup := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    have ha_not : a ∉ rest := (List.nodup_cons.mp hxs).1
    have hrest_nd : rest.Nodup := (List.nodup_cons.mp hxs).2
    simp only [List.filter_cons]
    cases P a
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih hrest_nd
    · simp only [↓reduceIte, List.nodup_cons]
      exact ⟨fun h => ha_not (List.mem_filter.mp h).1, ih hrest_nd⟩

/-- Helper: `(xs.filter P).length + (xs.filter (!P ·)).length = xs.length`. -/
theorem length_filter_add_not_aux {α : Type} (xs : List α) (P : α → Bool) :
    (xs.filter P).length + (xs.filter (fun x => !P x)).length = xs.length := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filter_cons, List.length_cons]
    cases P a <;> simp <;> omega

/-- Modular additive cancellation: `(S + A) % p = (S + B) % p` with `A, B < p` implies `A = B`. -/
theorem mod_add_cancel {p S A B : Nat} (hp : p > 0) (hA : A < p) (hB : B < p)
    (h : (S + A) % p = (S + B) % p) : A = B := by
  have h1 : (S % p + A) % p = (S % p + B) % p := by
    rw [Nat.mod_add_mod, Nat.mod_add_mod]; exact h
  have hS : S % p < p := Nat.mod_lt S hp
  have hmod_ge : ∀ x y, x < p → y < p → ¬(x + y < p) → (x + y) % p = x + y - p := by
    intro x y hx hy hge
    have hrew : x + y = (x + y - p) + p := by omega
    calc (x + y) % p = ((x + y - p) + p) % p := congrArg (· % p) hrew
      _ = (x + y - p) % p := Nat.add_mod_right _ _
      _ = x + y - p := Nat.mod_eq_of_lt (by omega)
  by_cases hcA : S % p + A < p <;> by_cases hcB : S % p + B < p
  · rw [Nat.mod_eq_of_lt hcA, Nat.mod_eq_of_lt hcB] at h1; omega
  · rw [Nat.mod_eq_of_lt hcA, hmod_ge _ _ hS hB hcB] at h1; omega
  · rw [hmod_ge _ _ hS hA hcA, Nat.mod_eq_of_lt hcB] at h1; omega
  · rw [hmod_ge _ _ hS hA hcA, hmod_ge _ _ hS hB hcB] at h1; omega

/-- Helper: `Nodup` for `map` when `f` is injective on elements of `xs`. -/
theorem nodup_map_inj_on {α β : Type} {xs : List α} {f : α → β}
    (hxs : xs.Nodup) (hinj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons]
    have ha_not : a ∉ rest := (List.nodup_cons.mp hxs).1
    have hrest_nd : rest.Nodup := (List.nodup_cons.mp hxs).2
    refine ⟨?_, ih hrest_nd (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨b, hb, hba⟩ := hmem
    have heq := hinj b (List.mem_cons_of_mem a hb) a List.mem_cons_self hba
    exact ha_not (heq ▸ hb)

theorem nodup_allVecs (p ℓ : Nat) : (allVecs p ℓ).Nodup := by
  induction ℓ with
  | zero => simp [allVecs]
  | succ m ih =>
    simp only [allVecs, allFin]
    apply nodup_flatMap_aux (List.nodup_finRange p)
    · intro a _
      apply nodup_map_inj_on ih
      intro r1 _ r2 _ heq
      funext j
      have h1 := congrFun heq ⟨j.val + 1, by omega⟩
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel] at h1
      exact h1
    · intro a _ b _ hab v hv1 hv2
      rw [List.mem_map] at hv1 hv2
      obtain ⟨r1, _, hr1⟩ := hv1
      obtain ⟨r2, _, hr2⟩ := hv2
      have h0 : v ⟨0, by omega⟩ = a := by rw [← hr1]; simp
      have h0' : v ⟨0, by omega⟩ = b := by rw [← hr2]; simp
      exact hab (h0.symm.trans h0')

/-- Permutation invariance of `sumList` modulo `1`. -/
theorem eqMod1_sumList_perm {α : Type} {xs ys : List α} (hperm : List.Perm xs ys) (f : α → QPhase) :
    QPhase.EqMod1 (QPhase.sumList xs f) (QPhase.sumList ys f) := by
  induction hperm with
  | nil => exact QPhase.eqMod1_refl 0
  | cons x _ ih => exact QPhase.eqMod1_add_congr (QPhase.eqMod1_refl (f x)) ih
  | swap x y rest =>
    simp only [QPhase.sumList]
    refine QPhase.eqMod1_trans (QPhase.eqMod1_symm (QPhase.eqMod1_add_assoc _ _ _)) ?_
    refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (QPhase.eqMod1_add_comm _ _) (QPhase.eqMod1_refl _)) ?_
    exact QPhase.eqMod1_add_assoc _ _ _
  | trans _ _ ih1 ih2 => exact QPhase.eqMod1_trans ih1 ih2

/-- Bijection invariance of `sumList` modulo `1` between `Nodup` lists. -/
theorem eqMod1_sumList_bijection {α β : Type} (xs : List α) (ys : List β)
    (hxs : xs.Nodup) (hys : ys.Nodup)
    (fwd : α → β) (bwd : β → α)
    (hfwd_mem : ∀ a, a ∈ xs → fwd a ∈ ys)
    (hbwd_mem : ∀ b, b ∈ ys → bwd b ∈ xs)
    (hleft : ∀ a, a ∈ xs → bwd (fwd a) = a)
    (hright : ∀ b, b ∈ ys → fwd (bwd b) = b)
    (f : α → QPhase) (g : β → QPhase)
    (hfg : ∀ a, a ∈ xs → QPhase.EqMod1 (f a) (g (fwd a))) :
    QPhase.EqMod1 (QPhase.sumList xs f) (QPhase.sumList ys g) := by
  have hmap_eq : QPhase.EqMod1 (QPhase.sumList xs f) (QPhase.sumList (xs.map fwd) g) := by
    rw [QPhase.eqMod1_sumList_map]
    exact QPhase.eqMod1_sumList_congr hfg
  have hnodup_map : (xs.map fwd).Nodup := by
    apply nodup_map_inj_on hxs
    intro a1 ha1 a2 ha2 heq
    have := congrArg bwd heq
    rw [hleft a1 ha1, hleft a2 ha2] at this
    exact this
  have hmem_iff : ∀ b, b ∈ xs.map fwd ↔ b ∈ ys := by
    intro b
    constructor
    · intro hb
      rw [List.mem_map] at hb
      obtain ⟨a, ha, rfl⟩ := hb
      exact hfwd_mem a ha
    · intro hb
      rw [List.mem_map]
      exact ⟨bwd b, hbwd_mem b hb, hright b hb⟩
  have hperm : List.Perm (xs.map fwd) ys :=
    (List.perm_ext_iff_of_nodup hnodup_map hys).mpr hmem_iff
  exact QPhase.eqMod1_trans hmap_eq (eqMod1_sumList_perm hperm g)

/-- Nested composition of orbit sums along a list of shift vectors. -/
def nestedOrbitSum {p ℓ : Nat} (hp : p > 0) : List (Vec p ℓ) → (Vec p ℓ → QPhase) → (Vec p ℓ → QPhase)
  | [], f => f
  | v :: rest, f => orbitSum hp v (nestedOrbitSum hp rest f)

/-- Each vector in `vs` drops the Clifford level by `p - 1`. -/
theorem nestedOrbitSum_level_drop {p ℓ K : Nat} (hp : IsPrime p) (vs : List (Vec p ℓ))
    (hK : (p - 1) * vs.length ≤ K) {f : Vec p ℓ → QPhase} (hf : InDiagClifford p ℓ hp.pos K f) :
    InDiagClifford p ℓ hp.pos (K - (p - 1) * vs.length) (nestedOrbitSum hp.pos vs f) := by
  induction vs generalizing K with
  | nil => simpa [nestedOrbitSum] using hf
  | cons v rest ih =>
    simp only [nestedOrbitSum, List.length_cons] at hK ⊢
    have hK_rest : (p - 1) * rest.length ≤ K := by
      have : (p - 1) * (rest.length + 1) = (p - 1) * rest.length + (p - 1) := Nat.mul_succ _ _
      omega
    have hsub := ih hK_rest hf
    have hK_step : p - 1 ≤ K - (p - 1) * rest.length := by
      have : (p - 1) * (rest.length + 1) = (p - 1) * rest.length + (p - 1) := Nat.mul_succ _ _
      omega
    have hdrop := orbit_sum_level_drop hp hK_step v hsub
    have heq : K - (p - 1) * rest.length - (p - 1) = K - (p - 1) * (rest.length + 1) := by
      have : (p - 1) * (rest.length + 1) = (p - 1) * rest.length + (p - 1) := Nat.mul_succ _ _
      omega
    rwa [heq] at hdrop

/-- Linear combination `x + ∑_{i < m} c_i · vs[i]` in `Vec p ℓ`. -/
def vecLinComb {p ℓ : Nat} (hp : p > 0) (x : Vec p ℓ) :
    (vs : List (Vec p ℓ)) → Vec p vs.length → Vec p ℓ
  | [], _ => x
  | v :: rest, coeffs =>
    vecAdd hp
      (vecLinComb hp x rest (fun j => coeffs ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩))
      (vecScale hp (coeffs ⟨0, Nat.zero_lt_succ rest.length⟩).val v)

/-- Prefix `[0, 1, ..., m - 1]` as `List (Fin p)` for `m ≤ p`. -/
def finPrefix (p : Nat) : (m : Nat) → m ≤ p → List (Fin p)
  | 0, _ => []
  | k + 1, hk => finPrefix p k (by omega) ++ [⟨k, by omega⟩]

theorem finPrefix_length (p m : Nat) (hm : m ≤ p) : (finPrefix p m hm).length = m := by
  induction m with
  | zero => rfl
  | succ k ih => simp [finPrefix, ih]

theorem finPrefix_getElem (p m : Nat) (hm : m ≤ p) (i : Nat) (hi : i < (finPrefix p m hm).length) :
    (finPrefix p m hm)[i]'hi = ⟨i, by rw [finPrefix_length] at hi; omega⟩ := by
  induction m with
  | zero => simp [finPrefix] at hi
  | succ k ih =>
    simp only [finPrefix]
    by_cases hik : i < k
    · have hlen : i < (finPrefix p k (by omega)).length := by rw [finPrefix_length]; exact hik
      rw [List.getElem_append_left hlen]
      exact ih (by omega) hlen
    · have hieq : i = k := by rw [finPrefix_length] at hi; omega
      have hlen : ¬(i < (finPrefix p k (by omega)).length) := by rw [finPrefix_length]; omega
      rw [List.getElem_append_right (by omega)]
      have hidx : i - (finPrefix p k (by omega)).length = 0 := by rw [finPrefix_length]; omega
      simp [hieq]

/-- `sumQ p` agrees with `sumList (List.finRange p)` modulo `1`. -/
theorem eqMod1_sumQ_eq_sumList_finRange (p : Nat) (f : Fin p → QPhase) :
    QPhase.EqMod1 (QPhase.sumQ p (fun k => if h : k < p then f ⟨k, h⟩ else 0))
                  (QPhase.sumList (List.finRange p) f) := by
  have hgo : ∀ (m : Nat) (hm : m ≤ p),
      QPhase.EqMod1 (QPhase.sumQ m (fun k => if h : k < p then f ⟨k, h⟩ else 0))
                    (QPhase.sumList (finPrefix p m hm) f) := by
    intro m
    induction m with
    | zero => intro _; exact QPhase.eqMod1_refl 0
    | succ k ih =>
      intro hm
      simp only [QPhase.sumQ, finPrefix]
      have hk : k < p := by omega
      simp only [hk, ↓reduceDIte]
      have h1 := ih (by omega)
      have h2 := QPhase.eqMod1_sumList_append (finPrefix p k (by omega)) [⟨k, hk⟩] f
      simp only [QPhase.sumList] at h2
      have h3 := QPhase.eqMod1_trans (QPhase.eqMod1_add_congr h1 (QPhase.eqMod1_refl (f ⟨k, hk⟩)))
        (QPhase.eqMod1_add_congr (QPhase.eqMod1_refl _) (QPhase.eqMod1_symm (QPhase.eqMod1_add_zero _)))
      exact QPhase.eqMod1_trans h3 (QPhase.eqMod1_symm h2)
  have hmain := hgo p (Nat.le_refl p)
  have hlist : finPrefix p p (Nat.le_refl p) = List.finRange p := by
    apply List.ext_getElem
    · simp [finPrefix_length]
    · intro i h1 h2
      rw [finPrefix_getElem]
      simp
  rw [hlist] at hmain
  exact hmain

/-- `nestedOrbitSum hp vs f x` equals the sum of `f (vecLinComb hp x vs coeffs)` over `allVecs p vs.length`! -/
theorem nestedOrbitSum_eq_sumList_allVecs {p ℓ : Nat} (hp : p > 0) (vs : List (Vec p ℓ))
    (f : Vec p ℓ → QPhase) (x : Vec p ℓ) :
    QPhase.EqMod1 (nestedOrbitSum hp vs f x)
      (QPhase.sumList (allVecs p vs.length) (fun coeffs => f (vecLinComb hp x vs coeffs))) := by
  induction vs generalizing x with
  | nil =>
    simp only [nestedOrbitSum, List.length_nil, allVecs, QPhase.sumList, vecLinComb]
    exact QPhase.eqMod1_symm (QPhase.eqMod1_add_zero (f x))
  | cons v rest ih =>
    simp only [nestedOrbitSum, orbitSum, List.length_cons]
    -- Convert sumQ p to sumList (List.finRange p)
    have h1 : QPhase.EqMod1
        (QPhase.sumQ p (fun k => nestedOrbitSum hp rest f (vecAdd hp x (vecScale hp k v))))
        (QPhase.sumList (allFin p) (fun a => nestedOrbitSum hp rest f (vecAdd hp x (vecScale hp a.val v)))) := by
      have hq := eqMod1_sumQ_eq_sumList_finRange p (fun a => nestedOrbitSum hp rest f (vecAdd hp x (vecScale hp a.val v)))
      refine QPhase.eqMod1_trans (QPhase.eqMod1_sumQ_congr ?_) hq
      intro k hk
      simp only [hk, ↓reduceDIte]
      exact QPhase.eqMod1_refl _
    -- Apply ih inside sumList (allFin p)
    have h2 : QPhase.EqMod1
        (QPhase.sumList (allFin p) (fun a => nestedOrbitSum hp rest f (vecAdd hp x (vecScale hp a.val v))))
        (QPhase.sumList (allFin p) (fun a =>
          QPhase.sumList (allVecs p rest.length) (fun cs =>
            f (vecLinComb hp (vecAdd hp x (vecScale hp a.val v)) rest cs)))) :=
      QPhase.eqMod1_sumList_congr (fun a _ => ih (vecAdd hp x (vecScale hp a.val v)))
    -- Note that vecLinComb hp (vecAdd hp x y) rest cs = vecAdd hp (vecLinComb hp x rest cs) y!
    have hshift_lin : ∀ (rs : List (Vec p ℓ)) (base shift : Vec p ℓ) (cs : Vec p rs.length),
        vecLinComb hp (vecAdd hp base shift) rs cs = vecAdd hp (vecLinComb hp base rs cs) shift := by
      intro rs
      induction rs with
      | nil => intro base shift cs; rfl
      | cons w ws ihw =>
        intro base shift cs
        simp only [vecLinComb]
        rw [ihw base shift _, vecAdd_assoc, vecAdd_comm hp shift _, ← vecAdd_assoc]
    -- Expand sumList (allVecs p (rest.length + 1)) = sumList (allFin p) (fun a => sumList (allVecs p rest.length) ...)
    have hflat : ∀ (xs : List (Fin p)) (g : Fin p → List (Vec p (rest.length + 1))) (F : Vec p (rest.length + 1) → QPhase),
        QPhase.EqMod1 (QPhase.sumList (xs.flatMap g) F)
                      (QPhase.sumList xs (fun a => QPhase.sumList (g a) F)) := by
      intro xs g F
      induction xs with
      | nil => exact QPhase.eqMod1_refl 0
      | cons a tl ihtl =>
        simp only [List.flatMap_cons, QPhase.sumList]
        exact QPhase.eqMod1_trans (QPhase.eqMod1_sumList_append _ _ _)
          (QPhase.eqMod1_add_congr (QPhase.eqMod1_refl _) ihtl)
    have h3 : QPhase.EqMod1
        (QPhase.sumList (allVecs p (rest.length + 1)) (fun coeffs => f (vecLinComb hp x (v :: rest) coeffs)))
        (QPhase.sumList (allFin p) (fun a =>
          QPhase.sumList (allVecs p rest.length) (fun cs =>
            f (vecLinComb hp (vecAdd hp x (vecScale hp a.val v)) rest cs)))) := by
      simp only [allVecs]
      refine QPhase.eqMod1_trans (hflat (allFin p) _ _) ?_
      apply QPhase.eqMod1_sumList_congr
      intro a _
      rw [QPhase.eqMod1_sumList_map]
      apply QPhase.eqMod1_sumList_congr
      intro cs _
      simp only [vecLinComb]
      rw [hshift_lin rest x (vecScale hp a.val v) cs]
      have hrest : (fun j : Fin rest.length =>
          if h : j.val + 1 = 0 then a else cs ⟨j.val + 1 - 1, by omega⟩) = cs := by
        funext j
        simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
      simp only [↓reduceDIte, hrest]
      exact QPhase.eqMod1_refl _
    exact QPhase.eqMod1_trans h1 (QPhase.eqMod1_trans h2 (QPhase.eqMod1_symm h3))

/-- Literal finite-field Radon transform along direction `w ∈ ℤ_p^ℓ`:
`(R_w f)(u) := ∑_{y ∈ ℤ_p^ℓ : w · y = u} f(y)`. -/
def radonTransform {p ℓ : Nat} (hp : p > 0) (w : Vec p ℓ)
    (f : Vec p ℓ → QPhase) (u : Vec p 1) : QPhase :=
  QPhase.sumList (allVecs p ℓ)
    (fun y => if vecDot hp w y = u ⟨0, by omega⟩ then f y else 0)

/-- Pullback along any additive map `φ : Vec p 1 → Vec p ℓ` preserves Clifford level. -/
theorem inDiagClifford_pullback_additive {p ℓ L : Nat} {hp : p > 0}
    (φ : Vec p 1 → Vec p ℓ)
    (hφ : ∀ u s, φ (vecAdd hp u s) = vecAdd hp (φ u) (φ s))
    {g : Vec p ℓ → QPhase} (hg : InDiagClifford p ℓ hp L g) :
    InDiagClifford p 1 hp L (fun u => g (φ u)) := by
  induction L generalizing g with
  | zero => intro u1 u2; exact hg (φ u1) (φ u2)
  | succ k ih =>
    intro s
    have hcomm : FunEqMod1 (fun u => delta hp (φ s) g (φ u))
                           (delta hp s (fun u => g (φ u))) := by
      intro u; dsimp only [delta]; rw [hφ u s]; exact QPhase.eqMod1_refl _
    exact inDiagClifford_congr hcomm (ih (hg (φ s)))

/-- Helper: `sumList` filtered by a decidable predicate equals summing `if P y then f y else 0`. -/
theorem eqMod1_sumList_filter {α : Type} (xs : List α) (P : α → Bool) (f : α → QPhase) :
    QPhase.EqMod1 (QPhase.sumList (xs.filter P) f)
                  (QPhase.sumList xs (fun y => if P y then f y else 0)) := by
  induction xs with
  | nil => exact QPhase.eqMod1_refl 0
  | cons a rest ih =>
    simp only [List.filter_cons, QPhase.sumList]
    cases hpa : P a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact QPhase.eqMod1_trans ih (QPhase.eqMod1_symm (QPhase.eqMod1_zero_add _))
    · simp only [↓reduceIte, QPhase.sumList]
      exact QPhase.eqMod1_add_congr (QPhase.eqMod1_refl (f a)) ih

/--
**Theorem 1c (`hyperplane_radon_level_drop`)**:
For every prime `p`, every `ℓ ≥ 1`, every `K ≥ (p - 1) * (ℓ - 1)`, every nonzero
`w ∈ ℤ_p^ℓ` (witnessed by a pivot index `j0 : Fin ℓ` with `(w j0).val ≠ 0`), and every
`f ∈ 𝒞_d^{(K), ℓ}`, the single-qudit finite-field Radon transform `R_w f` lies in
`𝒞_d^{(K - (p - 1) * (ℓ - 1)), 1}`!
-/
theorem hyperplane_radon_level_drop {p ℓ K : Nat} (hp : IsPrime p) (hℓ : ℓ ≥ 1)
    (hK : (p - 1) * (ℓ - 1) ≤ K) (w : Vec p ℓ) (j0 : Fin ℓ) (hw : (w j0).val ≠ 0)
    {f : Vec p ℓ → QPhase} (hf : InDiagClifford p ℓ hp.pos K f) :
    InDiagClifford p 1 hp.pos (K - (p - 1) * (ℓ - 1)) (radonTransform hp.pos w f) := by
  let inv0 : Nat := modInv p (w j0).val
  have hinv : inv0 < p ∧ ((w j0).val * inv0) % p = 1 :=
    modInv_spec hp (by omega) (w j0).isLt
  -- Ordered list of the `ℓ - 1` non-pivot indices
  let otherIdx : List (Fin ℓ) := (List.finRange ℓ).filter (fun j => decide (j ≠ j0))
  have hother_nodup : otherIdx.Nodup := nodup_filter_aux _ (List.nodup_finRange ℓ)
  have hother_mem : ∀ j : Fin ℓ, j ∈ otherIdx ↔ j ≠ j0 := by
    intro j; simp [otherIdx, List.mem_filter, List.mem_finRange]
  have hother_len : otherIdx.length = ℓ - 1 := by
    have hcount := length_filter_add_not_aux (List.finRange ℓ) (fun j => decide (j ≠ j0))
    have hnot : ((List.finRange ℓ).filter (fun j => !decide (j ≠ j0))) = [j0] := by
      have hnod : ((List.finRange ℓ).filter (fun j => !decide (j ≠ j0))).Nodup :=
        nodup_filter_aux _ (List.nodup_finRange ℓ)
      have hmem : ∀ x, x ∈ ((List.finRange ℓ).filter (fun j => !decide (j ≠ j0))) ↔ x ∈ [j0] := by
        intro x; simp [List.mem_filter, List.mem_finRange]
      have hperm := (List.perm_ext_iff_of_nodup hnod (by simp)).mpr hmem
      exact List.Perm.eq_singleton hperm
    have hlen_fin : (List.finRange ℓ).length = ℓ := List.length_finRange
    rw [hnot, hlen_fin] at hcount
    simp only [List.length_singleton] at hcount
    change otherIdx.length + 1 = ℓ at hcount
    omega
  -- Kernel basis vector for each non-pivot index j ≠ j0:
  -- e_j - inv0 * w[j] * e_{j0}
  let kerVec : Fin ℓ → Vec p ℓ := fun j i =>
    if i = j then ⟨1 % p, Nat.mod_lt _ hp.pos⟩
    else if i = j0 then ⟨(p - (inv0 * (w j).val) % p) % p, Nat.mod_lt _ hp.pos⟩
    else ⟨0, hp.pos⟩
  let vs : List (Vec p ℓ) := otherIdx.map kerVec
  have hvs_len : vs.length = ℓ - 1 := by simp [vs, hother_len]
  -- Base vector mapping u ∈ Vec p 1 to (u_0 * inv0) · e_{j0}
  let baseVec : Vec p 1 → Vec p ℓ := fun u i =>
    if i = j0 then ⟨((u ⟨0, by omega⟩).val * inv0) % p, Nat.mod_lt _ hp.pos⟩
    else ⟨0, hp.pos⟩
  have hbase_add : ∀ u s, baseVec (vecAdd hp.pos u s) = vecAdd hp.pos (baseVec u) (baseVec s) := by
    intro u s; funext i; apply Fin.ext
    by_cases hi : i = j0
    · simp only [baseVec, vecAdd, hi, ↓reduceIte]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.add_mul, Nat.add_mod]
    · simp only [baseVec, vecAdd, hi, ↓reduceIte, Nat.add_zero, Nat.zero_mod]
  -- Key step: prove nestedOrbitSum hp.pos vs f (baseVec u) ≡ radonTransform hp.pos w f u!
  have hg_level : InDiagClifford p ℓ hp.pos (K - (p - 1) * (ℓ - 1)) (nestedOrbitSum hp.pos vs f) := by
    have h := nestedOrbitSum_level_drop hp vs (by rw [hvs_len]; exact hK) hf
    rwa [hvs_len] at h
  have hpull : InDiagClifford p 1 hp.pos (K - (p - 1) * (ℓ - 1)) (fun u => nestedOrbitSum hp.pos vs f (baseVec u)) :=
    inDiagClifford_pullback_additive baseVec hbase_add hg_level
  refine inDiagClifford_congr ?_ hpull
  intro u
  -- Show nestedOrbitSum vs f (baseVec u) ≡ radonTransform w f u via explicit bijection!
  have h1 := nestedOrbitSum_eq_sumList_allVecs hp.pos vs f (baseVec u)
  -- Convert radonTransform to sumList over filtered hyperplane list
  let hyper : List (Vec p ℓ) := (allVecs p ℓ).filter (fun y => decide (vecDot hp.pos w y = u ⟨0, by omega⟩))
  have h2 : QPhase.EqMod1 (QPhase.sumList hyper f) (radonTransform hp.pos w f u) := by
    have hf_eq := eqMod1_sumList_filter (allVecs p ℓ) (fun y => decide (vecDot hp.pos w y = u ⟨0, by omega⟩)) f
    refine QPhase.eqMod1_trans hf_eq (QPhase.eqMod1_sumList_congr ?_)
    intro y _
    by_cases hdy : vecDot hp.pos w y = u ⟨0, by omega⟩
    · simp [QPhase.eqMod1_refl]
    · simp [QPhase.eqMod1_refl]
  let fwd : Vec p vs.length → Vec p ℓ := fun coeffs => vecLinComb hp.pos (baseVec u) vs coeffs
  let bwd : Vec p ℓ → Vec p vs.length := fun y r =>
    y (otherIdx[r.val]'(by have hr := r.isLt; simp only [vs, List.length_map] at hr; exact hr))
  have hcoord : ∀ (sub : List (Fin ℓ)) (hnd : sub.Nodup) (hne : ∀ j ∈ sub, j ≠ j0)
      (base : Vec p ℓ) (cs : Vec p (sub.map kerVec).length),
      (∀ (r : Fin sub.length),
        (vecLinComb hp.pos base (sub.map kerVec) cs (sub[r.val]'r.isLt)).val =
          ((base (sub[r.val]'r.isLt)).val + (cs ⟨r.val, by simp [r.isLt]⟩).val) % p) ∧
      (∀ (i : Fin ℓ), i ∉ sub → i ≠ j0 →
        (vecLinComb hp.pos base (sub.map kerVec) cs i).val = (base i).val) ∧
      ((vecDot hp.pos w (vecLinComb hp.pos base (sub.map kerVec) cs)).val = (vecDot hp.pos w base).val) := by
    intro sub
    induction sub with
    | nil =>
      intro _ _ base cs
      exact ⟨fun r => Fin.elim0 r, fun _ _ _ => rfl, rfl⟩
    | cons a tl ihtl =>
      intro hnd hne base cs
      have ha_ne : a ≠ j0 := hne a List.mem_cons_self
      have ha_not_tl : a ∉ tl := (List.nodup_cons.mp hnd).1
      have htl_nd : tl.Nodup := (List.nodup_cons.mp hnd).2
      have htl_ne : ∀ j ∈ tl, j ≠ j0 := fun j hj => hne j (List.mem_cons_of_mem a hj)
      let cs_tl : Vec p (tl.map kerVec).length := fun j =>
        cs ⟨j.val + 1, by have hj := j.isLt; simp only [List.length_map, List.length_cons] at hj ⊢; omega⟩
      have hrec := ihtl htl_nd htl_ne base cs_tl
      have hker_dot : (vecDot hp.pos w (kerVec a)).val = 0 := by
        -- Sum over i < ℓ has only two nonzero terms: i = a (gives w[a]) and i = j0 (gives w[j0] * (p - inv0 * w[a] % p))!
        simp only [vecDot]
        have hsum_two : ∀ n,
            sumNat n (fun i => if h : i < ℓ then (w ⟨i, h⟩).val * (kerVec a ⟨i, h⟩).val else 0) =
            (if a.val < n then (w a).val * (1 % p) else 0) +
            (if j0.val < n then (w j0).val * ((p - (inv0 * (w a).val) % p) % p) else 0) := by
          intro n
          induction n with
          | zero => simp [sumNat]
          | succ k ihk =>
            simp only [sumNat, ihk]
            by_cases hkℓ : k < ℓ
            · simp only [hkℓ, ↓reduceDIte]
              by_cases hka : k = a.val
              · have hkj : k ≠ j0.val := by intro h; apply ha_ne; apply Fin.ext; omega
                have hfin : (⟨k, hkℓ⟩ : Fin ℓ) = a := Fin.ext hka
                have hka_lt : ¬(a.val < k) := by omega
                have hka_lt1 : a.val < k + 1 := by omega
                have hkj_iff : (j0.val < k + 1) ↔ (j0.val < k) := by omega
                simp only [hfin, kerVec, ↓reduceIte, hka_lt, hka_lt1, hkj_iff]
                omega
              · by_cases hkj : k = j0.val
                · have hfin : (⟨k, hkℓ⟩ : Fin ℓ) = j0 := Fin.ext hkj
                  have hne_fin : j0 ≠ a := ha_ne.symm
                  have hkj_lt : ¬(j0.val < k) := by omega
                  have hkj_lt1 : j0.val < k + 1 := by omega
                  have hka_iff : (a.val < k + 1) ↔ (a.val < k) := by omega
                  simp only [hfin, kerVec, hne_fin, ↓reduceIte, hkj_lt, hkj_lt1, hka_iff]
                  omega
                · have hne1 : (⟨k, hkℓ⟩ : Fin ℓ) ≠ a := fun h => hka (congrArg Fin.val h)
                  have hne2 : (⟨k, hkℓ⟩ : Fin ℓ) ≠ j0 := fun h => hkj (congrArg Fin.val h)
                  have hka_iff : (a.val < k + 1) ↔ (a.val < k) := by omega
                  have hkj_iff : (j0.val < k + 1) ↔ (j0.val < k) := by omega
                  simp only [kerVec, hne1, hne2, ↓reduceIte, Nat.mul_zero, hka_iff, hkj_iff]
                  omega
            · have hka1 : a.val < k := by omega
              have hka2 : a.val < k + 1 := by omega
              have hkj1 : j0.val < k := by omega
              have hkj2 : j0.val < k + 1 := by omega
              simp only [hkℓ, ↓reduceDIte, hka1, hka2, hkj1, hkj2, ↓reduceIte]
              omega
        rw [hsum_two ℓ]
        simp only [a.isLt, j0.isLt, ↓reduceIte]
        have hp2 := hp.1
        rw [Nat.mod_eq_of_lt (show 1 < p by omega), Nat.mul_one]
        -- Show ((w a).val + (w j0).val * ((p - (inv0 * (w a).val) % p) % p)) % p = 0!
        have hwa_inv : ((w j0).val * ((inv0 * (w a).val) % p)) % p = (w a).val % p := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod, hinv.2, Nat.one_mul, Nat.mod_mod]
        have hlt_sub : (inv0 * (w a).val) % p < p := Nat.mod_lt _ hp.pos
        by_cases hz : (inv0 * (w a).val) % p = 0
        · rw [hz, Nat.sub_zero, Nat.mod_self, Nat.mul_zero, Nat.add_zero]
          rw [hz, Nat.mul_zero, Nat.zero_mod] at hwa_inv
          exact hwa_inv.symm
        · have hsub_lt : p - (inv0 * (w a).val) % p < p := by omega
          rw [Nat.mod_eq_of_lt hsub_lt]
          -- (w a) + (w j0) * (p - r) ≡ (w a) + (w j0)*p - (w j0)*r ≡ (w a) - (w a) = 0 (mod p)!
          have hadd_p : ((w a).val + (w j0).val * (p - (inv0 * (w a).val) % p) +
                         (w j0).val * ((inv0 * (w a).val) % p)) % p =
                        ((w a).val + (w j0).val * p) % p := by
            congr 1
            have : (w j0).val * (p - (inv0 * (w a).val) % p) + (w j0).val * ((inv0 * (w a).val) % p) =
                   (w j0).val * p := by
              rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
            omega
          rw [Nat.add_mod, hwa_inv] at hadd_p
          rw [Nat.add_mul_mod_self_right] at hadd_p
          have hwa_lt := (w a).isLt
          have hrem_lt : ((w a).val + (w j0).val * (p - (inv0 * (w a).val) % p)) % p < p := Nat.mod_lt _ hp.pos
          rw [Nat.mod_eq_of_lt hwa_lt] at hadd_p
          -- (R + (w a)) % p = (w a) with R < p and (w a) < p => R = 0!
          by_cases hR0 : ((w a).val + (w j0).val * (p - (inv0 * (w a).val) % p)) % p = 0
          · exact hR0
          · exfalso
            by_cases hsum_lt : ((w a).val + (w j0).val * (p - (inv0 * (w a).val) % p)) % p + (w a).val < p
            · rw [Nat.mod_eq_of_lt hsum_lt] at hadd_p; omega
            · have hrew : ((w a).val + (w j0).val * (p - (inv0 * (w a).val) % p)) % p + (w a).val =
                          (((w a).val + (w j0).val * (p - (inv0 * (w a).val) % p)) % p + (w a).val - p) + p := by omega
              rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hadd_p
              omega
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨rv, hrv⟩
        change (vecAdd hp.pos (vecLinComb hp.pos base (tl.map kerVec) cs_tl)
                  (vecScale hp.pos (cs ⟨0, by simp⟩).val (kerVec a)) ((a :: tl)[rv]'hrv)).val = _
        simp only [vecAdd, vecScale]
        cases rv with
        | zero =>
          simp only [List.getElem_cons_zero]
          have hbase_a := hrec.2.1 a ha_not_tl ha_ne
          rw [hbase_a]
          simp only [kerVec, ↓reduceIte]
          have hp2 := hp.1
          simp only [Nat.mod_eq_of_lt (show 1 < p by omega), Nat.mul_one,
                     Nat.mod_eq_of_lt (cs ⟨0, by simp⟩).isLt]
        | succ k =>
          simp only [List.getElem_cons_succ]
          have hktl : k < tl.length := by simp only [List.length_cons] at hrv; omega
          have hrec_k := hrec.1 ⟨k, hktl⟩
          have hne_a : tl[k]'hktl ≠ a := fun h => ha_not_tl (h ▸ List.getElem_mem hktl)
          have hne_j0 : tl[k]'hktl ≠ j0 := htl_ne _ (List.getElem_mem hktl)
          simp only [kerVec, hne_a, hne_j0, ↓reduceIte, Nat.mul_zero, Nat.zero_mod, Nat.add_zero]
          rw [Nat.mod_eq_of_lt (vecLinComb hp.pos base (tl.map kerVec) cs_tl (tl[k]'hktl)).isLt]
          exact hrec_k
      · intro i hi hij0
        change (vecAdd hp.pos (vecLinComb hp.pos base (tl.map kerVec) cs_tl)
                  (vecScale hp.pos (cs ⟨0, by simp⟩).val (kerVec a)) i).val = _
        simp only [vecAdd, vecScale]
        have hia : i ≠ a := fun h => hi (h ▸ List.mem_cons_self)
        have hitl : i ∉ tl := fun h => hi (List.mem_cons_of_mem a h)
        simp only [kerVec, hia, hij0, ↓reduceIte, Nat.mul_zero, Nat.zero_mod, Nat.add_zero]
        rw [Nat.mod_eq_of_lt (vecLinComb hp.pos base (tl.map kerVec) cs_tl i).isLt]
        exact hrec.2.1 i hitl hij0
      · change (vecDot hp.pos w (vecAdd hp.pos (vecLinComb hp.pos base (tl.map kerVec) cs_tl)
                  (vecScale hp.pos (cs ⟨0, by simp⟩).val (kerVec a)))).val = _
        rw [vecDot_add_right, hrec.2.2]
        -- Show vecDot w (vecScale c (kerVec a)) = 0
        have hdot_scale : ∀ c, (vecDot hp.pos w (vecScale hp.pos c (kerVec a))).val = 0 := by
          intro c
          induction c with
          | zero =>
            rw [vecScale_zero]
            simp only [vecDot, vecZero]
            have hz : ∀ n, sumNat n (fun i => if h : i < ℓ then (w ⟨i, h⟩).val * 0 else 0) = 0 := by
              intro n
              induction n with
              | zero => rfl
              | succ m ihm =>
                change sumNat m (fun i => if h : i < ℓ then (w ⟨i, h⟩).val * 0 else 0) +
                       (if h : m < ℓ then (w ⟨m, h⟩).val * 0 else 0) = 0
                rw [ihm]
                by_cases hm : m < ℓ <;> simp [hm]
            rw [hz ℓ, Nat.zero_mod]
          | succ m ihm =>
            rw [vecScale_succ, vecDot_add_right, ihm, hker_dot, Nat.add_zero, Nat.zero_mod]
        rw [hdot_scale, Nat.add_zero, Nat.mod_eq_of_lt (vecDot hp.pos w base).isLt]
  -- Also compute vecDot w (baseVec u) = u 0!
  have hbase_dot : vecDot hp.pos w (baseVec u) = u ⟨0, by omega⟩ := by
    apply Fin.ext
    simp only [vecDot]
    have hsum1 : ∀ n, sumNat n (fun i => if h : i < ℓ then (w ⟨i, h⟩).val * (baseVec u ⟨i, h⟩).val else 0) =
        if j0.val < n then (w j0).val * (((u ⟨0, by omega⟩).val * inv0) % p) else 0 := by
      intro n
      induction n with
      | zero => simp [sumNat]
      | succ k ihk =>
        simp only [sumNat, ihk]
        by_cases hkℓ : k < ℓ
        · simp only [hkℓ, ↓reduceDIte]
          by_cases hkj : k = j0.val
          · have hfin : (⟨k, hkℓ⟩ : Fin ℓ) = j0 := Fin.ext hkj
            have hlt1 : ¬(j0.val < k) := by omega
            have hlt2 : j0.val < k + 1 := by omega
            simp only [hfin, baseVec, ↓reduceIte, hlt1, hlt2, Nat.zero_add]
          · have hne : (⟨k, hkℓ⟩ : Fin ℓ) ≠ j0 := fun h => hkj (congrArg Fin.val h)
            have hiff : (j0.val < k + 1) ↔ (j0.val < k) := by omega
            simp only [baseVec, hne, ↓reduceIte, Nat.mul_zero, Nat.add_zero, hiff]
        · have h1 : j0.val < k := by omega
          have h2 : j0.val < k + 1 := by omega
          simp only [hkℓ, ↓reduceDIte, h1, h2, ↓reduceIte, Nat.add_zero]
    rw [hsum1 ℓ]
    simp only [j0.isLt, ↓reduceIte]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_left_comm, Nat.mul_mod, hinv.2,
        Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (u ⟨0, by omega⟩).isLt]
  -- Now apply eqMod1_sumList_bijection between `allVecs p vs.length` and `hyper`!
  have hother_ne : ∀ j ∈ otherIdx, j ≠ j0 := fun j hj => (hother_mem j).mp hj
  have hbij : QPhase.EqMod1
      (QPhase.sumList (allVecs p vs.length) (fun coeffs => f (fwd coeffs)))
      (QPhase.sumList hyper f) := by
    apply eqMod1_sumList_bijection (allVecs p vs.length) hyper
      (nodup_allVecs p vs.length) (nodup_filter_aux _ (nodup_allVecs p ℓ))
      fwd bwd
    · intro cs _
      simp only [hyper, List.mem_filter, decide_eq_true_eq]
      refine ⟨mem_allVecs _, ?_⟩
      apply Fin.ext
      have hdot := (hcoord otherIdx hother_nodup hother_ne (baseVec u) cs).2.2
      rw [hdot]
      exact congrArg Fin.val hbase_dot
    · intro y _; exact mem_allVecs _
    · intro cs _
      funext r
      apply Fin.ext
      have hr : r.val < otherIdx.length := by have h1 := r.isLt; simp only [vs, List.length_map] at h1; exact h1
      have hc := (hcoord otherIdx hother_nodup hother_ne (baseVec u) cs).1 ⟨r.val, hr⟩
      change (vecLinComb hp.pos (baseVec u) (otherIdx.map kerVec) cs (otherIdx[r.val]'hr)).val = (cs r).val
      rw [hc]
      have hne_j0 : otherIdx[r.val]'hr ≠ j0 := hother_ne _ (List.getElem_mem hr)
      simp only [baseVec, hne_j0, ↓reduceIte, Nat.zero_add, Nat.mod_eq_of_lt (cs _).isLt]
      rfl
    · intro y hy
      simp only [hyper, List.mem_filter, decide_eq_true_eq] at hy
      have hy_dot : vecDot hp.pos w y = u ⟨0, by omega⟩ := hy.2
      have hagree_ne : ∀ i : Fin ℓ, i ≠ j0 → fwd (bwd y) i = y i := by
        intro i hi
        have him : i ∈ otherIdx := (hother_mem i).mpr hi
        obtain ⟨r, hr, hir⟩ := List.getElem_of_mem him
        apply Fin.ext
        have hc := (hcoord otherIdx hother_nodup hother_ne (baseVec u) (bwd y)).1 ⟨r, hr⟩
        rw [hir] at hc
        change (vecLinComb hp.pos (baseVec u) (otherIdx.map kerVec) (bwd y) i).val = (y i).val
        rw [hc]
        simp only [baseVec, hi, ↓reduceIte, Nat.zero_add]
        have hbwd_r : (bwd y ⟨r, by simp [vs, hr]⟩).val = (y i).val := by simp [bwd, hir]
        rw [hbwd_r, Nat.mod_eq_of_lt (y i).isLt]
      have hdot_eq : (vecDot hp.pos w (fwd (bwd y))).val = (vecDot hp.pos w y).val := by
        have hdot := (hcoord otherIdx hother_nodup hother_ne (baseVec u) (bwd y)).2.2
        rw [hdot, hy_dot]
        exact congrArg Fin.val hbase_dot
      funext i
      by_cases hi : i = j0
      · rw [hi]
        apply Fin.ext
        have hsplit_dot : ∀ (v : Vec p ℓ) (n : Nat),
            sumNat n (fun k => if h : k < ℓ then (w ⟨k, h⟩).val * (v ⟨k, h⟩).val else 0) =
            sumNat n (fun k => if h : k < ℓ then (if ⟨k, h⟩ = j0 then 0 else (w ⟨k, h⟩).val * (v ⟨k, h⟩).val) else 0) +
            (if j0.val < n then (w j0).val * (v j0).val else 0) := by
          intro v n
          induction n with
          | zero => simp [sumNat]
          | succ k ihk =>
            simp only [sumNat, ihk]
            by_cases hkℓ : k < ℓ
            · simp only [hkℓ, ↓reduceDIte]
              by_cases hkj : k = j0.val
              · have hfin : (⟨k, hkℓ⟩ : Fin ℓ) = j0 := Fin.ext hkj
                have h1 : ¬(j0.val < k) := by omega
                have h2 : j0.val < k + 1 := by omega
                simp only [hfin, ↓reduceIte, h1, h2]
              · have hne : (⟨k, hkℓ⟩ : Fin ℓ) ≠ j0 := fun h => hkj (congrArg Fin.val h)
                have hiff : (j0.val < k + 1) ↔ (j0.val < k) := by omega
                simp only [hne, ↓reduceIte, hiff]
                omega
            · have h1 : j0.val < k := by omega
              have h2 : j0.val < k + 1 := by omega
              simp only [hkℓ, ↓reduceDIte, h1, h2, ↓reduceIte]
              omega
        have hrest_eq :
            sumNat ℓ (fun k => if h : k < ℓ then (if ⟨k, h⟩ = j0 then 0 else (w ⟨k, h⟩).val * (fwd (bwd y) ⟨k, h⟩).val) else 0) =
            sumNat ℓ (fun k => if h : k < ℓ then (if ⟨k, h⟩ = j0 then 0 else (w ⟨k, h⟩).val * (y ⟨k, h⟩).val) else 0) := by
          apply sumNat_congr
          intro k hk
          simp only [hk, ↓reduceDIte]
          by_cases hfin : (⟨k, hk⟩ : Fin ℓ) = j0
          · simp [hfin]
          · simp only [hfin, ↓reduceIte, hagree_ne ⟨k, hk⟩ hfin]
        simp only [vecDot] at hdot_eq
        rw [hsplit_dot (fwd (bwd y)) ℓ, hsplit_dot y ℓ, hrest_eq] at hdot_eq
        simp only [j0.isLt, ↓reduceIte] at hdot_eq
        have hcancel : ((w j0).val * (fwd (bwd y) j0).val) % p = ((w j0).val * (y j0).val) % p := by
          let S := sumNat ℓ (fun k => if h : k < ℓ then if ⟨k, h⟩ = j0 then 0 else (w ⟨k, h⟩).val * (y ⟨k, h⟩).val else 0)
          apply mod_add_cancel (S := S) hp.pos (Nat.mod_lt _ hp.pos) (Nat.mod_lt _ hp.pos)
          rw [Nat.add_mod_mod, Nat.add_mod_mod]
          exact hdot_eq
        have hmul_inv : (inv0 * (((w j0).val * (fwd (bwd y) j0).val) % p)) % p =
                        (inv0 * (((w j0).val * (y j0).val) % p)) % p :=
          congrArg (fun z => (inv0 * z) % p) hcancel
        rw [Nat.mul_mod_mod, Nat.mul_mod_mod, ← Nat.mul_assoc, ← Nat.mul_assoc,
            Nat.mul_mod (inv0 * (w j0).val), Nat.mul_mod (inv0 * (w j0).val),
            Nat.mul_comm inv0, hinv.2, Nat.one_mul, Nat.one_mul, Nat.mod_mod, Nat.mod_mod,
            Nat.mod_eq_of_lt (fwd (bwd y) j0).isLt, Nat.mod_eq_of_lt (y j0).isLt] at hmul_inv
        exact hmul_inv
      · exact hagree_ne i hi
    · intro cs _; exact QPhase.eqMod1_refl _
  exact QPhase.eqMod1_trans h1 (QPhase.eqMod1_trans hbij h2)

end CliffordRadon
