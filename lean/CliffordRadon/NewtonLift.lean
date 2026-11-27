module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import CliffordRadon.OrbitDrop

/-!
# First-Principles Multivariate Newton / CGK Characterization & Lifting (`CliffordRadon/NewtonLift.lean`)

Proves from first principles (zero external axioms, zero Mathlib):
1. Basis-shift characterization: `InDiagClifford p ℓ hp (L + 1) f ↔ ∀ j, InDiagClifford p ℓ hp L (Δ_{e_j} f)`.
2. Exact Clifford level of every binomial-basis gate `∏_i binom(x_i, a_i) / p^M`:
   `(p - 1)(M - 1) + ∑ a_i` (via the exact wrap-around identity
   `binom([x+1]_p, a) - binom(x, a) = binom(x, a-1) - binom(p, a) · binom(x, p-1)`).
3. Exact multivariate Newton expansion `φ(x) ≡ ∑_a binomProd(x, a) · (multiDelta a φ)(0) (mod 1)`.
4. Exact `p`-adic order bound on Newton coefficients (Cui–Gottesman–Krishna 2017, Thm. 2)
   derived directly from Theorem 1 (`p_mul_level_drop` & `p_mul_delta_zero_of_le`)!
5. Exact `p^(ℓ-1)` Lifting Theorem (`cgk_lift_exists`): every `φ ∈ 𝒞_d^{(L), ℓ}` admits a lift
   `tilde_φ ∈ 𝒞_d^{(L + (p - 1)(ℓ - 1)), ℓ}` with `p^(ℓ-1) · tilde_φ(x) ≡ φ(x) - φ(0) (mod 1)`.
-/

@[expose] public section

namespace CliffordRadon

/-! ## 1. Basis-Shift Characterization of `InDiagClifford` -/

/-- Exact cocycle identity for discrete differences: `Δ_{u + w} f(x) ≡ Δ_u f(x) + Δ_w f(x) + Δ_u (Δ_w f)(x)`. -/
theorem delta_vecAdd {p ℓ : Nat} (hp : p > 0) (u w : Vec p ℓ) (f : Vec p ℓ → QPhase) (x : Vec p ℓ) :
    QPhase.EqMod1 (delta hp (vecAdd hp u w) f x)
      (delta hp u f x + delta hp w f x + delta hp u (delta hp w f) x) := by
  dsimp only [delta]
  rw [← vecAdd_assoc]
  apply QPhase.eqMod1_of_eqQ
  generalize f (vecAdd hp (vecAdd hp x u) w) = A, f (vecAdd hp x u) = B,
             f (vecAdd hp x w) = C, f x = D
  -- A - D == (B - D) + (C - D) + ((A - B) - (C - D))
  change (A.num * (D.den : Int) + (-D.num) * (A.den : Int)) *
         ((((B.den * D.den) * (C.den * D.den)) * ((A.den * B.den) * (C.den * D.den)) : Nat) : Int) =
         ((((B.num * (D.den : Int) + (-D.num) * (B.den : Int)) * ((C.den * D.den : Nat) : Int) +
            (C.num * (D.den : Int) + (-D.num) * (C.den : Int)) * ((B.den * D.den : Nat) : Int)) *
            (((A.den * B.den) * (C.den * D.den) : Nat) : Int) +
           ((A.num * (B.den : Int) + (-B.num) * (A.den : Int)) * ((C.den * D.den : Nat) : Int) +
            (-(C.num * (D.den : Int) + (-D.num) * (C.den : Int))) * ((A.den * B.den : Nat) : Int)) *
            (((B.den * D.den) * (C.den * D.den) : Nat) : Int)) *
          ((A.den * D.den : Nat) : Int))
  simp only [Int.natCast_mul]; grind

/-- Decomposing any vector `v : Vec p ℓ` as a sum of basis vectors `∑_{i < k} v_i · e_i`. -/
def vecTrunc {p ℓ : Nat} (hp : p > 0) (k : Nat) (v : Vec p ℓ) : Vec p ℓ :=
  fun i => if i.val < k then v i else ⟨0, hp⟩

theorem vecTrunc_zero {p ℓ : Nat} (hp : p > 0) (v : Vec p ℓ) :
    vecTrunc hp 0 v = vecZero p ℓ hp := by
  funext i; simp [vecTrunc, vecZero]

theorem vecTrunc_full {p ℓ : Nat} (hp : p > 0) (v : Vec p ℓ) :
    vecTrunc hp ℓ v = v := by
  funext i; simp [vecTrunc, i.isLt]

theorem vecTrunc_succ {p ℓ : Nat} (hp : p > 0) (k : Nat) (hk : k < ℓ) (v : Vec p ℓ) :
    vecTrunc hp (k + 1) v = vecAdd hp (vecTrunc hp k v) (vecScale hp (v ⟨k, hk⟩).val (vecBasis hp ⟨k, hk⟩)) := by
  funext i; apply Fin.ext
  simp only [vecTrunc, vecAdd, vecScale, vecBasis]
  by_cases hik : i.val < k
  · have hlt1 : i.val < k + 1 := by omega
    have hne : i ≠ ⟨k, hk⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    simp only [hik, hlt1, hne, ↓reduceIte, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_eq_of_lt (v i).isLt]
  · by_cases hieq : i.val = k
    · have hfin : i = ⟨k, hk⟩ := Fin.ext hieq
      rw [hfin]
      simp only [show k < k + 1 by omega, show ¬(k < k) by omega, ↓reduceIte, Nat.zero_add]
      by_cases hp1 : p = 1
      · subst hp1; have := (v ⟨k, hk⟩).isLt; omega
      · have hp2 : 1 < p := by omega
        rw [Nat.mod_eq_of_lt hp2, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (v ⟨k, hk⟩).isLt]
    · have hlt1 : ¬(i.val < k + 1) := by omega
      have hne : i ≠ ⟨k, hk⟩ := fun h => hieq (congrArg Fin.val h)
      simp only [hik, hlt1, hne, ↓reduceIte, Nat.mul_zero, Nat.zero_mod, Nat.add_zero]

/-- If `∀ j, Δ_{e_j} f ∈ 𝒞_d^{(L)}`, then `f ∈ 𝒞_d^{(L + 1)}` (basis-shift sufficiency)! -/
theorem inDiagClifford_of_basis_deltas {p ℓ L : Nat} {hp : p > 0} {f : Vec p ℓ → QPhase}
    (h : ∀ j : Fin ℓ, InDiagClifford p ℓ hp L (delta hp (vecBasis hp j) f)) :
    InDiagClifford p ℓ hp (L + 1) f := by
  -- Prove by induction on L: simultaneously show `InDiagClifford (L+1) f` for all shifts v!
  -- Specifically, for fixed L, prove:
  -- (∀ j, InDiagClifford L (delta e_j f)) → ∀ v, InDiagClifford L (delta v f)
  -- Proof: for any u, w: if delta u f and delta w f are in C^{(L)}, and (by induction on L)
  -- delta u (delta w f) is in C^{(L-1)} ⊆ C^{(L)}, wait: we only know delta w f ∈ C^{(L)},
  -- so delta u (delta w f) is AUTOMATICALLY in C^{(L - 1)} ⊆ C^{(L)} (when L ≥ 1) or ≡ 0 (when L = 0)!!
  -- OH!! NO INDUCTION ON L EVEN NEEDED!!
  have hadd : ∀ u w, InDiagClifford p ℓ hp L (delta hp u f) → InDiagClifford p ℓ hp L (delta hp w f) →
      InDiagClifford p ℓ hp L (delta hp (vecAdd hp u w) f) := by
    intro u w hu hw
    refine inDiagClifford_congr (funEqMod1_symm (delta_vecAdd hp u w f)) ?_
    apply inDiagClifford_add (inDiagClifford_add hu hw)
    cases L with
    | zero =>
      -- delta w f is constant mod 1 => delta u (delta w f) ≡ 0 (constant mod 1)!
      intro x y
      have hx : QPhase.EqMod1 (delta hp u (delta hp w f) x) 0 := by
        dsimp only [delta]; rw [QPhase.eqMod1_sub_zero_iff]; exact hw _ _
      have hy : QPhase.EqMod1 (delta hp u (delta hp w f) y) 0 := by
        dsimp only [delta]; rw [QPhase.eqMod1_sub_zero_iff]; exact hw _ _
      exact QPhase.eqMod1_trans hx (QPhase.eqMod1_symm hy)
    | succ m =>
      exact inDiagClifford_mono (hw u)
  have hzero : InDiagClifford p ℓ hp L (delta hp (vecZero p ℓ hp) f) := by
    refine inDiagClifford_congr ?_ (inDiagClifford_zero_fun hp)
    intro x; dsimp only [delta]; rw [vecAdd_zero]
    exact QPhase.eqMod1_symm (QPhase.eqMod1_sub_self _)
  have hscale : ∀ (j : Fin ℓ) (c : Nat), InDiagClifford p ℓ hp L (delta hp (vecScale hp c (vecBasis hp j)) f) := by
    intro j c
    induction c with
    | zero => rw [vecScale_zero]; exact hzero
    | succ m ih => rw [vecScale_succ]; exact hadd _ _ ih (h j)
  intro v
  have htrunc : ∀ k, k ≤ ℓ → InDiagClifford p ℓ hp L (delta hp (vecTrunc hp k v) f) := by
    intro k
    induction k with
    | zero => intro _; rw [vecTrunc_zero]; exact hzero
    | succ m ih =>
      intro hm
      rw [vecTrunc_succ hp m (by omega) v]
      exact hadd _ _ (ih (by omega)) (hscale ⟨m, by omega⟩ _)
  have hfull := htrunc ℓ (Nat.le_refl ℓ)
  rwa [vecTrunc_full] at hfull

/-! ## 2. Binomial Basis Functions and Exact Clifford Level -/

/-- Product over `0..n-1` in `Nat`. -/
def prodNat (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 1
  | k + 1 => prodNat k f * f k

theorem prodNat_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    prodNat n f = prodNat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [prodNat]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

/-- Factor out index `j < n` from `prodNat n f`. -/
theorem prodNat_split {n : Nat} (j : Fin n) (f : Nat → Nat) :
    prodNat n f = f j.val * prodNat n (fun i => if i = j.val then 1 else f i) := by
  have hgo : ∀ m, prodNat m f = (if j.val < m then f j.val else 1) *
      prodNat m (fun i => if i = j.val then 1 else f i) := by
    intro m
    induction m with
    | zero => simp [prodNat]
    | succ k ih =>
      simp only [prodNat, ih]
      by_cases hjk : k = j.val
      · rw [hjk]
        simp only [show ¬(j.val < j.val) by omega, show j.val < j.val + 1 by omega, ↓reduceIte, Nat.one_mul, Nat.mul_one]
        exact Nat.mul_comm _ _
      · have hiff : (j.val < k + 1) ↔ (j.val < k) := by omega
        simp only [hjk, hiff, ↓reduceIte, Nat.mul_assoc]
  have h := hgo n
  simpa only [j.isLt, ↓reduceIte] using h

/-- Multivariate binomial basis polynomial `∏_{i < ℓ} binom (x i) (a i)`. -/
def binomProd {p ℓ : Nat} (x a : Vec p ℓ) : Nat :=
  prodNat ℓ (fun i => if h : i < ℓ then binom (x ⟨i, h⟩).val (a ⟨i, h⟩).val else 1)

/-- Degree (sum of coordinates) of a multi-index `a : Vec p ℓ`. -/
def multiDeg {p ℓ : Nat} (a : Vec p ℓ) : Nat :=
  sumNat ℓ (fun i => if h : i < ℓ then (a ⟨i, h⟩).val else 0)

/-- Split `multiDeg a = (a j).val + rest`. -/
theorem multiDeg_update_dec {p ℓ : Nat} (a : Vec p ℓ) (j : Fin ℓ) (hj : (a j).val ≥ 1)
    (a' : Vec p ℓ) (h1 : (a' j).val = (a j).val - 1) (h2 : ∀ i, i ≠ j → a' i = a i) :
    multiDeg a' + 1 = multiDeg a := by
  have hgo : ∀ m, sumNat m (fun i => if h : i < ℓ then (a' ⟨i, h⟩).val else 0) +
      (if j.val < m then 1 else 0) =
      sumNat m (fun i => if h : i < ℓ then (a ⟨i, h⟩).val else 0) := by
    intro m
    induction m with
    | zero => simp [sumNat]
    | succ k ih =>
      simp only [sumNat]
      by_cases hkℓ : k < ℓ
      · simp only [hkℓ, ↓reduceDIte]
        by_cases hkj : k = j.val
        · have hfin : (⟨k, hkℓ⟩ : Fin ℓ) = j := Fin.ext hkj
          have hlt1 : ¬(j.val < k) := by omega
          have hlt2 : j.val < k + 1 := by omega
          simp only [hfin, hlt1, hlt2, ↓reduceIte, Nat.add_zero] at ih ⊢
          omega
        · have hne : (⟨k, hkℓ⟩ : Fin ℓ) ≠ j := fun h => hkj (congrArg Fin.val h)
          have hiff : (j.val < k + 1) ↔ (j.val < k) := by omega
          simp only [hiff, h2 _ hne] at ih ⊢
          omega
      · have hlt1 : j.val < k := by omega
        have hlt2 : j.val < k + 1 := by omega
        simp only [hkℓ, ↓reduceDIte, hlt1, hlt2, ↓reduceIte] at ih ⊢
        omega
  have h := hgo ℓ
  simpa only [multiDeg, j.isLt, ↓reduceIte] using h

/-- Exact 1D wrap-around difference identity for binomial coefficients on `Fin p`:
`binom ((x + 1) % p) a - binom x a = binom x (a - 1) - binom p a * binom x (p - 1)` in `Int`
for all `x < p` and `1 ≤ a < p`. -/
theorem binom_wrap_diff {p x a : Nat} (hp : p ≥ 2) (hx : x < p) (ha1 : 1 ≤ a) (_hap : a < p) :
    (binom ((x + 1) % p) a : Int) - (binom x a : Int) =
    (binom x (a - 1) : Int) - (binom p a : Int) * (binom x (p - 1) : Int) := by
  by_cases hxp : x + 1 < p
  · rw [Nat.mod_eq_of_lt hxp, binom_gt (show x < p - 1 by omega)]
    have ha0 : (a - 1) + 1 = a := by omega
    have hpas : binom (x + 1) a = binom x (a - 1) + binom x a := by
      have h1 : binom (x + 1) ((a - 1) + 1) = binom x (a - 1) + binom x ((a - 1) + 1) := rfl
      rw [ha0] at h1; exact h1
    rw [hpas]; omega
  · have hxeq : x = p - 1 := by omega
    subst hxeq
    have hp1 : (p - 1) + 1 = p := by omega
    rw [hp1, Nat.mod_self, binom_self]
    have ha0 : (a - 1) + 1 = a := by omega
    have hb0 : binom 0 a = 0 := by rw [← ha0]; rfl
    have hpas : binom p a = binom (p - 1) (a - 1) + binom (p - 1) a := by
      have h1 : binom ((p - 1) + 1) ((a - 1) + 1) = binom (p - 1) (a - 1) + binom (p - 1) ((a - 1) + 1) := rfl
      rw [hp1, ha0] at h1
      exact h1
    rw [hb0, hpas]
    grind

/-- Exact binomial phase function `x ↦ binomProd x a / p^M`. -/
def binomPhase {p ℓ : Nat} (hp : p > 0) (a : Vec p ℓ) (M : Nat) (x : Vec p ℓ) : QPhase :=
  QPhase.mkFrac (binomProd x a : Int) (p ^ M) (Nat.pow_pos hp)

/--
Exact Clifford-hierarchy level of every binomial basis gate:
For prime `p`, `M ≥ 1`, and any multi-index `a : Vec p ℓ`,
`binomProd x a / p^M ∈ 𝒞_d^{((p - 1)(M - 1) + multiDeg a), ℓ}`!
-/
theorem inDiagClifford_binomPhase {p ℓ : Nat} (hp : IsPrime p) :
    ∀ (L : Nat) (M : Nat) (a : Vec p ℓ), M ≥ 1 → (p - 1) * (M - 1) + multiDeg a ≤ L →
      InDiagClifford p ℓ hp.pos L (binomPhase hp.pos a M) := by
  intro L
  induction L with
  | zero =>
    intro M a hM hle
    have hp2 := hp.1
    have hM1 : M = 1 := by
      by_cases hm : M = 1
      · exact hm
      · exfalso
        have : (p - 1) * (M - 1) ≥ 1 := Nat.mul_pos (by omega) (by omega)
        omega
    have hdeg0 : multiDeg a = 0 := by omega
    -- Every coordinate of `a` is 0, so binomProd x a = 1 (constant)!
    have ha0 : ∀ i : Fin ℓ, (a i).val = 0 := by
      intro i
      have hle_i : ∀ m, i.val < m → (a i).val ≤ sumNat m (fun k => if h : k < ℓ then (a ⟨k, h⟩).val else 0) := by
        intro m
        induction m with
        | zero => intro hi; omega
        | succ k ih =>
          intro hi
          simp only [sumNat]
          by_cases hik : i.val = k
          · have hkℓ : k < ℓ := by omega
            have hfin : (⟨k, hkℓ⟩ : Fin ℓ) = i := Fin.ext hik.symm
            simp only [hkℓ, ↓reduceDIte, hfin]
            omega
          · have := ih (by omega); omega
      have := hle_i ℓ i.isLt
      change (a i).val ≤ multiDeg a at this
      omega
    have hconst : ∀ x : Vec p ℓ, binomProd x a = 1 := by
      intro x
      unfold binomProd
      have h1 : ∀ m, prodNat m (fun i => if h : i < ℓ then binom (x ⟨i, h⟩).val (a ⟨i, h⟩).val else 1) = 1 := by
        intro m
        induction m with
        | zero => rfl
        | succ k ih =>
          simp only [prodNat, ih, Nat.one_mul]
          by_cases hk : k < ℓ
          · simp only [hk, ↓reduceDIte, ha0 ⟨k, hk⟩, binom_zero]
          · simp only [hk, ↓reduceDIte]
      exact h1 ℓ
    intro x y
    unfold binomPhase
    rw [hconst x, hconst y]
    exact QPhase.eqMod1_refl _
  | succ L ih =>
    intro M a hM hle
    apply inDiagClifford_of_basis_deltas
    intro j
    -- Compute delta (vecBasis j) (binomPhase a M) x!
    by_cases haj : (a j).val = 0
    · -- Coordinate j has a_j = 0, so binomProd (x + e_j) a = binomProd x a! Difference is 0!
      have hsame : FunEqMod1 (fun _ => 0) (delta hp.pos (vecBasis hp.pos j) (binomPhase hp.pos a M)) := by
        intro x; dsimp only [delta, binomPhase]
        have heq : binomProd (vecAdd hp.pos x (vecBasis hp.pos j)) a = binomProd x a := by
          unfold binomProd
          apply prodNat_congr
          intro i hi
          simp only [hi, ↓reduceDIte]
          by_cases hij : (⟨i, hi⟩ : Fin ℓ) = j
          · rw [hij, haj, binom_zero, binom_zero]
          · have hcoord : vecAdd hp.pos x (vecBasis hp.pos j) ⟨i, hi⟩ = x ⟨i, hi⟩ := by
              apply Fin.ext
              simp only [vecAdd, vecBasis, hij, ↓reduceIte, Nat.add_zero, Nat.mod_eq_of_lt (x _).isLt]
            rw [hcoord]
        rw [heq]
        exact QPhase.eqMod1_symm (QPhase.eqMod1_sub_self _)
      exact inDiagClifford_congr hsame (inDiagClifford_zero_fun hp.pos)
    · -- Coordinate j has 1 ≤ a_j < p!
      -- Apply binom_wrap_diff to factor j:
      -- binomProd (x + e_j) a - binomProd x a = binomProd x a_dec - binom p a_j * binomProd x a_top!
      let a_dec : Vec p ℓ := fun i => if i = j then ⟨(a j).val - 1, by have := (a j).isLt; omega⟩ else a i
      let a_top : Vec p ℓ := fun i => if i = j then ⟨p - 1, by have := hp.1; omega⟩ else a i
      have hdeg_dec : multiDeg a_dec + 1 = multiDeg a :=
        multiDeg_update_dec a j (by omega) a_dec (by simp [a_dec]) (fun i hi => by simp [a_dec, hi])
      have hdvd : p ∣ binom p (a j).val := hp.dvd_binom (by omega) (a j).isLt
      obtain ⟨q, hq⟩ := hdvd
      -- Key pointwise identity: delta e_j (binomPhase a M) x ≡ binomPhase a_dec M x - q * (M=1 ? 0 : binomPhase a_top (M-1) x)!
      have hprod_diff : ∀ x : Vec p ℓ,
          (binomProd (vecAdd hp.pos x (vecBasis hp.pos j)) a : Int) - (binomProd x a : Int) =
          (binomProd x a_dec : Int) - (binom p (a j).val : Int) * (binomProd x a_top : Int) := by
        intro x
        have hsp : ∀ (v b : Vec p ℓ), binomProd v b =
            binom (v j).val (b j).val *
            prodNat ℓ (fun i => if i = j.val then 1 else if h : i < ℓ then binom (v ⟨i, h⟩).val (b ⟨i, h⟩).val else 1) := by
          intro v b
          unfold binomProd
          rw [prodNat_split j]
          simp only [j.isLt, ↓reduceDIte]
        rw [hsp (vecAdd hp.pos x (vecBasis hp.pos j)) a, hsp x a, hsp x a_dec, hsp x a_top]
        have hrest1 : prodNat ℓ (fun i => if i = j.val then 1 else if h : i < ℓ then binom (vecAdd hp.pos x (vecBasis hp.pos j) ⟨i, h⟩).val (a ⟨i, h⟩).val else 1) =
                      prodNat ℓ (fun i => if i = j.val then 1 else if h : i < ℓ then binom (x ⟨i, h⟩).val (a ⟨i, h⟩).val else 1) := by
          apply prodNat_congr; intro i hi
          by_cases hij : i = j.val
          · simp [hij]
          · have hne : (⟨i, hi⟩ : Fin ℓ) ≠ j := fun h => hij (congrArg Fin.val h)
            simp only [hij, hi, ↓reduceIte, ↓reduceDIte]
            have hc : (vecAdd hp.pos x (vecBasis hp.pos j) ⟨i, hi⟩).val = (x ⟨i, hi⟩).val := by
              simp [vecAdd, vecBasis, hne, Nat.mod_eq_of_lt (x _).isLt]
            rw [hc]
        have hrest2 : prodNat ℓ (fun i => if i = j.val then 1 else if h : i < ℓ then binom (x ⟨i, h⟩).val (a_dec ⟨i, h⟩).val else 1) =
                      prodNat ℓ (fun i => if i = j.val then 1 else if h : i < ℓ then binom (x ⟨i, h⟩).val (a ⟨i, h⟩).val else 1) := by
          apply prodNat_congr; intro i hi
          by_cases hij : i = j.val
          · simp [hij]
          · have hne : (⟨i, hi⟩ : Fin ℓ) ≠ j := fun h => hij (congrArg Fin.val h)
            simp [hij, hi, a_dec, hne]
        have hrest3 : prodNat ℓ (fun i => if i = j.val then 1 else if h : i < ℓ then binom (x ⟨i, h⟩).val (a_top ⟨i, h⟩).val else 1) =
                      prodNat ℓ (fun i => if i = j.val then 1 else if h : i < ℓ then binom (x ⟨i, h⟩).val (a ⟨i, h⟩).val else 1) := by
          apply prodNat_congr; intro i hi
          by_cases hij : i = j.val
          · simp [hij]
          · have hne : (⟨i, hi⟩ : Fin ℓ) ≠ j := fun h => hij (congrArg Fin.val h)
            simp [hij, hi, a_top, hne]
        rw [hrest1, hrest2, hrest3]
        have hxj : (vecAdd hp.pos x (vecBasis hp.pos j) j).val = ((x j).val + 1) % p := by
          simp only [vecAdd, vecBasis, ↓reduceIte]
          have hp2 := hp.1
          rw [Nat.mod_eq_of_lt (show 1 < p by omega)]
        rw [hxj]
        simp only [a_dec, a_top, ↓reduceIte]
        have hwrap := binom_wrap_diff hp.1 (x j).isLt (by omega) (a j).isLt
        generalize prodNat ℓ (fun i => if i = j.val then 1 else if h : i < ℓ then binom (x ⟨i, h⟩).val (a ⟨i, h⟩).val else 1) = R
        simp only [Int.natCast_mul]
        grind
      -- Case split M = 1 vs M ≥ 2!
      by_cases hM1 : M = 1
      · subst hM1
        have hdiff_eq : FunEqMod1 (binomPhase hp.pos a_dec 1) (delta hp.pos (vecBasis hp.pos j) (binomPhase hp.pos a 1)) := by
          intro x; dsimp only [delta, binomPhase, QPhase.mkFrac]
          -- (binomProd(x+e_j) - binomProd(x)) / p ≡ binomProd(x, a_dec) / p (mod 1) since p ∣ binom p a_j!
          refine ⟨(q : Int) * (binomProd x a_top : Int), ?_⟩
          have hpd := hprod_diff x
          change (binomProd x a_dec : Int) * ((p ^ 1 * p ^ 1 : Nat) : Int) -
                 ((binomProd (vecAdd hp.pos x (vecBasis hp.pos j)) a : Int) * (p ^ 1 : Int) +
                  (-(binomProd x a : Int)) * (p ^ 1 : Int)) * (p ^ 1 : Int) =
                 (q : Int) * (binomProd x a_top : Int) * ((p ^ 1 : Int) * ((p ^ 1 * p ^ 1 : Nat) : Int))
          simp only [Nat.pow_one, Int.natCast_mul]
          rw [hq, Int.natCast_mul] at hpd
          grind
        exact inDiagClifford_congr hdiff_eq (ih 1 a_dec (by omega) (by omega))
      · -- M ≥ 2: second term is -q * binomPhase a_top (M - 1)!
        have hM2 : M ≥ 2 := by omega
        have hpow_M : p ^ M = p * p ^ (M - 1) := by
          have hm1 : (M - 1) + 1 = M := by omega
          calc p ^ M = p ^ ((M - 1) + 1) := by rw [hm1]
            _ = p ^ (M - 1) * p := Nat.pow_succ p (M - 1)
            _ = p * p ^ (M - 1) := Nat.mul_comm _ _
        have hdiff_eq : FunEqMod1
            (fun x => binomPhase hp.pos a_dec M x - QPhase.zsmul (q : Int) (binomPhase hp.pos a_top (M - 1) x))
            (delta hp.pos (vecBasis hp.pos j) (binomPhase hp.pos a M)) := by
          intro x; dsimp only [delta, binomPhase, QPhase.mkFrac]
          apply QPhase.eqMod1_of_eqQ
          have hpd := hprod_diff x
          rw [hq, Int.natCast_mul] at hpd
          change ((binomProd x a_dec : Int) * (p ^ (M - 1) : Int) +
                  (-((q : Int) * (binomProd x a_top : Int))) * (p ^ M : Int)) * ((p ^ M * p ^ M : Nat) : Int) =
                 ((binomProd (vecAdd hp.pos x (vecBasis hp.pos j)) a : Int) * (p ^ M : Int) +
                  (-(binomProd x a : Int)) * (p ^ M : Int)) * ((p ^ M * p ^ (M - 1) : Nat) : Int)
          simp only [Int.natCast_mul]
          have hpow_int : (p : Int) ^ M = (p : Int) * (p : Int) ^ (M - 1) := by
            have h1 : ((p ^ M : Nat) : Int) = ((p * p ^ (M - 1) : Nat) : Int) := congrArg Nat.cast hpow_M
            simpa only [Int.natCast_pow, Int.natCast_mul] using h1
          rw [hpow_int]
          grind
        -- Check degree of a_top: multiDeg a_top ≤ multiDeg a + (p - 1) - (a j).val ≤ multiDeg a + (p - 2)!
        have hdeg_top : multiDeg a_top + (a j).val = multiDeg a + (p - 1) := by
          have hgo : ∀ m, sumNat m (fun i => if h : i < ℓ then (a_top ⟨i, h⟩).val else 0) +
              (if j.val < m then (a j).val else 0) =
              sumNat m (fun i => if h : i < ℓ then (a ⟨i, h⟩).val else 0) +
              (if j.val < m then (p - 1) else 0) := by
            intro m
            induction m with
            | zero => simp [sumNat]
            | succ k ihk =>
              simp only [sumNat]
              by_cases hkℓ : k < ℓ
              · simp only [hkℓ, ↓reduceDIte]
                by_cases hkj : k = j.val
                · have hfin : (⟨k, hkℓ⟩ : Fin ℓ) = j := Fin.ext hkj
                  have hlt1 : ¬(j.val < k) := by omega
                  have hlt2 : j.val < k + 1 := by omega
                  simp only [hfin, a_top, hlt1, hlt2, ↓reduceIte, Nat.add_zero] at ihk ⊢
                  omega
                · have hne : (⟨k, hkℓ⟩ : Fin ℓ) ≠ j := fun h => hkj (congrArg Fin.val h)
                  have hiff : (j.val < k + 1) ↔ (j.val < k) := by omega
                  simp only [a_top, hne, hiff, ↓reduceIte] at ihk ⊢
                  omega
              · have hlt1 : j.val < k := by omega
                have hlt2 : j.val < k + 1 := by omega
                simp only [hkℓ, ↓reduceDIte, hlt1, hlt2, ↓reduceIte] at ihk ⊢
                omega
          have h := hgo ℓ
          simpa only [multiDeg, j.isLt, ↓reduceIte] using h
        have hlevel_top : (p - 1) * ((M - 1) - 1) + multiDeg a_top ≤ L := by
          have hmul : (p - 1) * (M - 1) = (p - 1) * ((M - 1) - 1) + (p - 1) := by
            have hm1 : ((M - 1) - 1) + 1 = M - 1 := by omega
            calc (p - 1) * (M - 1) = (p - 1) * (((M - 1) - 1) + 1) := by rw [hm1]
              _ = (p - 1) * ((M - 1) - 1) + (p - 1) := Nat.mul_succ _ _
          omega
        exact inDiagClifford_congr hdiff_eq
          (inDiagClifford_sub (ih M a_dec hM (by omega))
            (inDiagClifford_zsmul (q : Int) (ih (M - 1) a_top (by omega) hlevel_top)))

/-! ## 3. Exact Multivariate Newton Expansion & First-Principles CGK Order Bound -/

/-- Apply iterated differences along coordinates `k, k+1, ..., ℓ-1` according to multi-index `a`. -/
def multiDeltaFrom {p ℓ : Nat} (hp : p > 0) (a : Vec p ℓ) (k : Nat) (f : Vec p ℓ → QPhase) :
    Vec p ℓ → QPhase :=
  if h : k < ℓ then
    iterDelta hp (vecBasis hp ⟨k, h⟩) (a ⟨k, h⟩).val (multiDeltaFrom hp a (k + 1) f)
  else f
termination_by ℓ - k

/-- Full multivariate discrete difference `Δ_{e_0}^{a_0} ⋯ Δ_{e_{ℓ-1}}^{a_{ℓ-1}} f`. -/
def multiDelta {p ℓ : Nat} (hp : p > 0) (a : Vec p ℓ) (f : Vec p ℓ → QPhase) : Vec p ℓ → QPhase :=
  multiDeltaFrom hp a 0 f

/-- Exact Clifford level drop of `multiDeltaFrom hp a k f`. -/
theorem inDiagClifford_multiDeltaFrom {p ℓ L : Nat} {hp : p > 0} (a : Vec p ℓ) (k : Nat)
    {f : Vec p ℓ → QPhase} (hf : InDiagClifford p ℓ hp L f) :
    sumNat ℓ (fun i => if h : i < ℓ then (if k ≤ i then (a ⟨i, h⟩).val else 0) else 0) ≤ L →
    InDiagClifford p ℓ hp (L - sumNat ℓ (fun i => if h : i < ℓ then (if k ≤ i then (a ⟨i, h⟩).val else 0) else 0)) (multiDeltaFrom hp a k f) := by
  suffices hgo : ∀ d k, ℓ - k = d →
      sumNat ℓ (fun i => if h : i < ℓ then (if k ≤ i then (a ⟨i, h⟩).val else 0) else 0) ≤ L →
      InDiagClifford p ℓ hp (L - sumNat ℓ (fun i => if h : i < ℓ then (if k ≤ i then (a ⟨i, h⟩).val else 0) else 0)) (multiDeltaFrom hp a k f) by
    exact hgo (ℓ - k) k rfl
  intro d
  induction d with
  | zero =>
    intro k hk
    have hge : ¬(k < ℓ) := by omega
    have hdeg0 : sumNat ℓ (fun i => if h : i < ℓ then (if k ≤ i then (a ⟨i, h⟩).val else 0) else 0) = 0 := by
      have h1 : ∀ m, m ≤ ℓ → sumNat m (fun i => if h : i < ℓ then (if k ≤ i then (a ⟨i, h⟩).val else 0) else 0) = 0 := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ n ihn =>
          intro hn
          change sumNat n _ + (if h : n < ℓ then (if k ≤ n then (a ⟨n, h⟩).val else 0) else 0) = 0
          rw [ihn (by omega)]
          have hkn : ¬(k ≤ n) := by omega
          simp [show n < ℓ by omega, hkn]
      exact h1 ℓ (Nat.le_refl ℓ)
    intro _
    rw [hdeg0, Nat.sub_zero]
    unfold multiDeltaFrom
    simp only [hge, ↓reduceDIte]
    exact hf
  | succ m ih =>
    intro k hk hle
    have hkℓ : k < ℓ := by omega
    have hsplit : sumNat ℓ (fun i => if h : i < ℓ then (if k ≤ i then (a ⟨i, h⟩).val else 0) else 0) =
        (a ⟨k, hkℓ⟩).val + sumNat ℓ (fun i => if h : i < ℓ then (if k + 1 ≤ i then (a ⟨i, h⟩).val else 0) else 0) := by
      have hgo2 : ∀ n,
          sumNat n (fun i => if h : i < ℓ then (if k ≤ i then (a ⟨i, h⟩).val else 0) else 0) =
          (if k < n then (a ⟨k, hkℓ⟩).val else 0) +
          sumNat n (fun i => if h : i < ℓ then (if k + 1 ≤ i then (a ⟨i, h⟩).val else 0) else 0) := by
        intro n
        induction n with
        | zero => simp [sumNat]
        | succ r ihr =>
          simp only [sumNat, ihr]
          by_cases hrℓ : r < ℓ
          · simp only [hrℓ, ↓reduceDIte]
            by_cases hrk : r = k
            · have h1 : ¬(k < r) := by omega
              have h2 : k < r + 1 := by omega
              have h3 : k ≤ r := by omega
              have h4 : ¬(k + 1 ≤ r) := by omega
              have hfin : (⟨r, hrℓ⟩ : Fin ℓ) = ⟨k, hkℓ⟩ := Fin.ext hrk
              simp only [h1, h2, h3, h4, hfin, ↓reduceIte]
              omega
            · have hiff1 : (k < r + 1) ↔ (k < r) := by omega
              have hiff2 : (k ≤ r) ↔ (k + 1 ≤ r) := by omega
              simp only [hiff1, hiff2]
              omega
          · have h1 : k < r := by omega
            have h2 : k < r + 1 := by omega
            simp only [hrℓ, ↓reduceDIte, h1, h2, ↓reduceIte]
            omega
      have h := hgo2 ℓ
      simpa only [hkℓ, ↓reduceIte] using h
    have hrec := ih (k + 1) (by omega) (by rw [hsplit] at hle; omega)
    unfold multiDeltaFrom
    simp only [hkℓ, ↓reduceDIte]
    have hdrop := inDiagClifford_iterDelta (r := (a ⟨k, hkℓ⟩).val) (vecBasis hp ⟨k, hkℓ⟩) (by rw [hsplit] at hle; omega) hrec
    have hsub_eq : L - sumNat ℓ (fun i => if h : i < ℓ then (if k + 1 ≤ i then (a ⟨i, h⟩).val else 0) else 0) -
        (a ⟨k, hkℓ⟩).val =
        L - sumNat ℓ (fun i => if h : i < ℓ then (if k ≤ i then (a ⟨i, h⟩).val else 0) else 0) := by
      rw [hsplit]; omega
    rwa [hsub_eq] at hdrop

/-- `multiDelta a f` vanishes mod `1` whenever `multiDeg a > L` and `f ∈ 𝒞_d^{(L), ℓ}`. -/
theorem multiDelta_zero_of_gt {p ℓ L : Nat} {hp : p > 0} (a : Vec p ℓ) {f : Vec p ℓ → QPhase}
    (hgt : L < multiDeg a) (hf : InDiagClifford p ℓ hp L f) (x : Vec p ℓ) :
    QPhase.EqMod1 (multiDelta hp a f x) 0 := by
  -- Generalize to multiDeltaFrom at arbitrary k!
  suffices hgo : ∀ d k, ℓ - k = d → ∀ (K : Nat) (g : Vec p ℓ → QPhase),
      InDiagClifford p ℓ hp K g →
      K < sumNat ℓ (fun i => if h : i < ℓ then (if k ≤ i then (a ⟨i, h⟩).val else 0) else 0) →
      ∀ y, QPhase.EqMod1 (multiDeltaFrom hp a k g y) 0 by
    have hdeg : sumNat ℓ (fun i => if h : i < ℓ then (if 0 ≤ i then (a ⟨i, h⟩).val else 0) else 0) = multiDeg a := by
      unfold multiDeg; apply sumNat_congr; intro i _; by_cases hi : i < ℓ <;> simp [hi]
    exact hgo ℓ 0 (Nat.sub_zero ℓ) L f hf (by rw [hdeg]; exact hgt) x
  intro d
  induction d with
  | zero =>
    intro k hk K g _ hK _
    have hge : ¬(k < ℓ) := by omega
    have hdeg0 : sumNat ℓ (fun i => if h : i < ℓ then (if k ≤ i then (a ⟨i, h⟩).val else 0) else 0) = 0 := by
      have h1 : ∀ m, m ≤ ℓ → sumNat m (fun i => if h : i < ℓ then (if k ≤ i then (a ⟨i, h⟩).val else 0) else 0) = 0 := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ n ihn =>
          intro hn
          change sumNat n _ + (if h : n < ℓ then (if k ≤ n then (a ⟨n, h⟩).val else 0) else 0) = 0
          rw [ihn (by omega)]; simp [show n < ℓ by omega, show ¬(k ≤ n) by omega]
      exact h1 ℓ (Nat.le_refl ℓ)
    omega
  | succ m ih =>
    intro k hk K g hg hK y
    have hkℓ : k < ℓ := by omega
    have hsplit : sumNat ℓ (fun i => if h : i < ℓ then (if k ≤ i then (a ⟨i, h⟩).val else 0) else 0) =
        (a ⟨k, hkℓ⟩).val + sumNat ℓ (fun i => if h : i < ℓ then (if k + 1 ≤ i then (a ⟨i, h⟩).val else 0) else 0) := by
      have hgo2 : ∀ n,
          sumNat n (fun i => if h : i < ℓ then (if k ≤ i then (a ⟨i, h⟩).val else 0) else 0) =
          (if k < n then (a ⟨k, hkℓ⟩).val else 0) +
          sumNat n (fun i => if h : i < ℓ then (if k + 1 ≤ i then (a ⟨i, h⟩).val else 0) else 0) := by
        intro n; induction n with
        | zero => simp [sumNat]
        | succ r ihr =>
          simp only [sumNat, ihr]
          by_cases hrℓ : r < ℓ
          · simp only [hrℓ, ↓reduceDIte]
            by_cases hrk : r = k
            · have hfin : (⟨r, hrℓ⟩ : Fin ℓ) = ⟨k, hkℓ⟩ := Fin.ext hrk
              simp only [show ¬(k < r) by omega, show k < r + 1 by omega,
                         show k ≤ r by omega, show ¬(k + 1 ≤ r) by omega, hfin, ↓reduceIte]; omega
            · simp only [show (k < r + 1) ↔ (k < r) by omega, show (k ≤ r) ↔ (k + 1 ≤ r) by omega]; omega
          · simp only [hrℓ, ↓reduceDIte, show k < r by omega, show k < r + 1 by omega, ↓reduceIte]; omega
      simpa only [hkℓ, ↓reduceIte] using hgo2 ℓ
    unfold multiDeltaFrom
    simp only [hkℓ, ↓reduceDIte]
    let tailDeg := sumNat ℓ (fun i => if h : i < ℓ then (if k + 1 ≤ i then (a ⟨i, h⟩).val else 0) else 0)
    by_cases htail : K < tailDeg
    · -- Already multiDeltaFrom (k + 1) g ≡ 0 everywhere, so iterDelta of it is 0!
      have hzero : ∀ z, QPhase.EqMod1 (multiDeltaFrom hp a (k + 1) g z) 0 :=
        ih (k + 1) (by omega) K g hg htail
      have hiter0 : ∀ r z, QPhase.EqMod1 (iterDelta hp (vecBasis hp ⟨k, hkℓ⟩) r (multiDeltaFrom hp a (k + 1) g) z) 0 := by
        intro r
        induction r with
        | zero => exact hzero
        | succ t iht =>
          intro z; dsimp only [iterDelta, delta]
          rw [QPhase.eqMod1_sub_zero_iff]
          exact QPhase.eqMod1_trans (iht _) (QPhase.eqMod1_symm (iht _))
      exact hiter0 _ y
    · -- tailDeg ≤ K, so multiDeltaFrom (k+1) g has level K - tailDeg < (a k).val!
      have hsub := inDiagClifford_multiDeltaFrom a (k + 1) hg (by omega)
      exact iterDelta_zero_of_gt (vecBasis hp ⟨k, hkℓ⟩) (by omega) hsub y

/-- Helper: `multiDeltaFrom` commutes with `nsmul c` modulo `1`. -/
theorem multiDeltaFrom_nsmul {p ℓ : Nat} (hp : p > 0) (c : Nat) (a : Vec p ℓ) (k : Nat)
    (f : Vec p ℓ → QPhase) (x : Vec p ℓ) :
    QPhase.EqMod1 (multiDeltaFrom hp a k (fun y => QPhase.nsmul c (f y)) x)
                  (QPhase.nsmul c (multiDeltaFrom hp a k f x)) := by
  suffices hgo : ∀ d k, ℓ - k = d → ∀ x,
      QPhase.EqMod1 (multiDeltaFrom hp a k (fun y => QPhase.nsmul c (f y)) x)
                    (QPhase.nsmul c (multiDeltaFrom hp a k f x)) by
    exact hgo (ℓ - k) k rfl x
  intro d
  induction d with
  | zero =>
    intro k hk x
    unfold multiDeltaFrom
    simp only [show ¬(k < ℓ) by omega, ↓reduceDIte]
    exact QPhase.eqMod1_refl _
  | succ m ih =>
    intro k hk x
    have hkℓ : k < ℓ := by omega
    unfold multiDeltaFrom
    simp only [hkℓ, ↓reduceDIte]
    have hiter : ∀ r (g1 g2 : Vec p ℓ → QPhase),
        (∀ z, QPhase.EqMod1 (g1 z) (QPhase.nsmul c (g2 z))) →
        ∀ z, QPhase.EqMod1 (iterDelta hp (vecBasis hp ⟨k, hkℓ⟩) r g1 z)
                           (QPhase.nsmul c (iterDelta hp (vecBasis hp ⟨k, hkℓ⟩) r g2 z)) := by
      intro r
      induction r with
      | zero => intro g1 g2 hg z; exact hg z
      | succ t iht =>
        intro g1 g2 hg z
        dsimp only [iterDelta, delta, QPhase.nsmul]
        exact QPhase.eqMod1_trans
          (QPhase.eqMod1_sub_congr (iht g1 g2 hg _) (iht g1 g2 hg _))
          (QPhase.eqMod1_symm (QPhase.eqMod1_zsmul_sub (c : Int) _ _))
    exact hiter (a ⟨k, hkℓ⟩).val _ _ (ih (k + 1) (by omega)) x

/--
**First-Principles CGK Order Bound (`newton_coeff_order`)**:
For prime `p`, `f ∈ 𝒞_d^{(L), ℓ}`, and any multi-index `a` with `1 ≤ multiDeg a ≤ L`,
setting `m := 1 + (L - multiDeg a) / (p - 1)`, we have:
`p ^ m · (multiDelta a f 0) ≡ 0 (mod 1)`!
-/
theorem newton_coeff_order {p ℓ L : Nat} (hp : IsPrime p) (a : Vec p ℓ)
    {f : Vec p ℓ → QPhase} (hf : InDiagClifford p ℓ hp.pos L f)
    (hpos : 1 ≤ multiDeg a) (hle : multiDeg a ≤ L) :
    let m := 1 + (L - multiDeg a) / (p - 1)
    QPhase.EqMod1 (QPhase.nsmul (p ^ m) (multiDelta hp.pos a f (vecZero p ℓ hp.pos))) 0 := by
  -- Find the FIRST coordinate k0 with (a k0).val ≥ 1!
  have hex : ∃ k0 : Nat, ∃ hk0 : k0 < ℓ, (a ⟨k0, hk0⟩).val ≥ 1 ∧
      ∀ j : Nat, ∀ hj : j < k0, (a ⟨j, by omega⟩).val = 0 := by
    have hgo : ∀ m (hm : m ≤ ℓ),
        (∃ k0 : Nat, ∃ hk0 : k0 < m, (a ⟨k0, by omega⟩).val ≥ 1 ∧
          ∀ j : Nat, ∀ hj : j < k0, (a ⟨j, by omega⟩).val = 0) ∨
        (∀ j : Nat, ∀ hj : j < m, (a ⟨j, by omega⟩).val = 0) := by
      intro m
      induction m with
      | zero => intro _; right; intro j hj; omega
      | succ r ihr =>
        intro hr
        rcases ihr (by omega) with ⟨k0, hk0, ha0, hprev⟩ | hall0
        · left; exact ⟨k0, by omega, ha0, hprev⟩
        · by_cases har : (a ⟨r, by omega⟩).val = 0
          · right
            intro j hj
            by_cases hjeq : j = r
            · subst hjeq; exact har
            · exact hall0 j (by omega)
          · left; exact ⟨r, by omega, by omega, hall0⟩
    rcases hgo ℓ (Nat.le_refl ℓ) with hex1 | hall0
    · exact hex1
    · exfalso
      have hz : multiDeg a = 0 := by
        unfold multiDeg
        have h1 : ∀ m, m ≤ ℓ → sumNat m (fun i => if h : i < ℓ then (a ⟨i, h⟩).val else 0) = 0 := by
          intro m; induction m with
          | zero => intro _; rfl
          | succ n ihn =>
            intro hn
            change sumNat n _ + (if h : n < ℓ then (a ⟨n, h⟩).val else 0) = 0
            rw [ihn (by omega)]
            simp [show n < ℓ by omega, hall0 n (by omega)]
        exact h1 ℓ (Nat.le_refl ℓ)
      omega
  obtain ⟨k0, hk0, hak0, hprev0⟩ := hex
  have hskip : ∀ k, k ≤ k0 → multiDeltaFrom hp.pos a k f = multiDeltaFrom hp.pos a k0 f := by
    intro k hk
    obtain ⟨d, hd⟩ : ∃ d, k0 - k = d := ⟨k0 - k, rfl⟩
    induction d generalizing k with
    | zero =>
      have : k = k0 := by omega
      subst this; rfl
    | succ r ihr =>
      have hkl : k < ℓ := by omega
      have hstep : multiDeltaFrom hp.pos a k f = multiDeltaFrom hp.pos a (k + 1) f := by
        rw [multiDeltaFrom]
        simp only [hkl, ↓reduceDIte, hprev0 k (by omega), iterDelta]
      rw [hstep]
      exact ihr (k + 1) (by omega) (by omega)
  have hmd_eq : multiDelta hp.pos a f =
      delta hp.pos (vecBasis hp.pos ⟨k0, hk0⟩)
        (iterDelta hp.pos (vecBasis hp.pos ⟨k0, hk0⟩) ((a ⟨k0, hk0⟩).val - 1)
          (multiDeltaFrom hp.pos a (k0 + 1) f)) := by
    unfold multiDelta
    rw [hskip 0 (Nat.zero_le k0)]
    have hstep : multiDeltaFrom hp.pos a k0 f =
        iterDelta hp.pos (vecBasis hp.pos ⟨k0, hk0⟩) (a ⟨k0, hk0⟩).val (multiDeltaFrom hp.pos a (k0 + 1) f) := by
      rw [multiDeltaFrom]
      simp only [hk0, ↓reduceDIte]
    rw [hstep]
    have ha1 : ((a ⟨k0, hk0⟩).val - 1) + 1 = (a ⟨k0, hk0⟩).val := by omega
    have hiter1 : iterDelta hp.pos (vecBasis hp.pos ⟨k0, hk0⟩) (((a ⟨k0, hk0⟩).val - 1) + 1)
        (multiDeltaFrom hp.pos a (k0 + 1) f) =
        delta hp.pos (vecBasis hp.pos ⟨k0, hk0⟩)
          (iterDelta hp.pos (vecBasis hp.pos ⟨k0, hk0⟩) ((a ⟨k0, hk0⟩).val - 1)
            (multiDeltaFrom hp.pos a (k0 + 1) f)) := rfl
    rw [ha1] at hiter1
    exact hiter1
  -- Let h := iterDelta e_{k0} (a[k0]-1) (multiDeltaFrom a (k0+1) f).
  -- Its level is L - (multiDeg a - 1)!
  let hfun := iterDelta hp.pos (vecBasis hp.pos ⟨k0, hk0⟩) ((a ⟨k0, hk0⟩).val - 1)
                (multiDeltaFrom hp.pos a (k0 + 1) f)
  have htail_eq : sumNat ℓ (fun i => if h : i < ℓ then (if k0 + 1 ≤ i then (a ⟨i, h⟩).val else 0) else 0) +
      (a ⟨k0, hk0⟩).val = multiDeg a := by
    unfold multiDeg
    have hgo2 : ∀ n, n ≤ ℓ →
        sumNat n (fun i => if h : i < ℓ then (if k0 + 1 ≤ i then (a ⟨i, h⟩).val else 0) else 0) +
        (if k0 < n then (a ⟨k0, hk0⟩).val else 0) =
        sumNat n (fun i => if h : i < ℓ then (a ⟨i, h⟩).val else 0) := by
      intro n; induction n with
      | zero => intro _; simp [sumNat]
      | succ r ihr =>
        intro hr
        simp only [sumNat]
        have hrℓ : r < ℓ := by omega
        simp only [hrℓ, ↓reduceDIte]
        by_cases hrk : r < k0
        · have h1 : ¬(k0 + 1 ≤ r) := by omega
          have h2 : ¬(k0 < r) := by omega
          have h3 : ¬(k0 < r + 1) := by omega
          simp only [h1, h3, ↓reduceIte, hprev0 r hrk]
          have := ihr (by omega); simp only [h2, ↓reduceIte] at this; omega
        · by_cases hreq : r = k0
          · have hfin : (⟨r, hrℓ⟩ : Fin ℓ) = ⟨k0, hk0⟩ := Fin.ext hreq
            simp only [show ¬(k0 + 1 ≤ r) by omega, show k0 < r + 1 by omega, ↓reduceIte, hfin]
            have := ihr (by omega); simp only [show ¬(k0 < r) by omega, ↓reduceIte] at this; omega
          · have h1 : k0 + 1 ≤ r := by omega
            have h2 : k0 < r := by omega
            have h3 : k0 < r + 1 := by omega
            simp only [h1, h3, ↓reduceIte]
            have := ihr (by omega); simp only [h2, ↓reduceIte] at this; omega
    simpa only [hk0, ↓reduceIte] using hgo2 ℓ (Nat.le_refl ℓ)
  have hh_level : InDiagClifford p ℓ hp.pos (L - (multiDeg a - 1)) hfun := by
    have h1 := inDiagClifford_multiDeltaFrom a (k0 + 1) hf (by omega)
    have h2 := inDiagClifford_iterDelta (r := (a ⟨k0, hk0⟩).val - 1) (vecBasis hp.pos ⟨k0, hk0⟩) (by omega) h1
    have hsub : L - sumNat ℓ (fun i => if h : i < ℓ then (if k0 + 1 ≤ i then (a ⟨i, h⟩).val else 0) else 0) -
        ((a ⟨k0, hk0⟩).val - 1) = L - (multiDeg a - 1) := by omega
    rwa [hsub] at h2
  -- Apply p_mul_level_drop q := (L - multiDeg a) / (p - 1) times to hfun!
  let q := (L - multiDeg a) / (p - 1)
  have hmul_drop : ∀ t K (g : Vec p ℓ → QPhase), (p - 1) * t ≤ K →
      InDiagClifford p ℓ hp.pos K g →
      InDiagClifford p ℓ hp.pos (K - (p - 1) * t) (fun y => QPhase.nsmul (p ^ t) (g y)) := by
    intro t
    induction t with
    | zero =>
      intro K g _ hg
      simp only [Nat.mul_zero, Nat.sub_zero, Nat.pow_zero]
      exact inDiagClifford_congr (fun y => QPhase.eqMod1_symm (QPhase.eqMod1_one_zsmul _)) hg
    | succ r ihr =>
      intro K g hK hg
      have hms := Nat.mul_succ (p - 1) r
      rw [hms] at hK
      have h1 := ihr K g (by omega) hg
      have h2 := p_mul_level_drop hp (by omega) h1
      have hsub : K - (p - 1) * r - (p - 1) = K - (p - 1) * (r + 1) := by rw [hms]; omega
      rw [hsub] at h2
      refine inDiagClifford_congr (fun y => ?_) h2
      simp only [QPhase.nsmul, Nat.pow_succ, Nat.mul_comm (p ^ r) p, Int.natCast_mul]
      exact QPhase.eqMod1_symm (QPhase.eqMod1_mul_zsmul (p : Int) (p ^ r : Int) _)
  have hq_le : (p - 1) * q ≤ L - (multiDeg a - 1) := by
    dsimp only [q]
    have hdiv := Nat.mul_div_le (L - multiDeg a) (p - 1)
    omega
  have hpqh : InDiagClifford p ℓ hp.pos (L - (multiDeg a - 1) - (p - 1) * q)
      (fun y => QPhase.nsmul (p ^ q) (hfun y)) :=
    hmul_drop q (L - (multiDeg a - 1)) hfun hq_le hh_level
  have hrem_le : L - (multiDeg a - 1) - (p - 1) * q ≤ p - 1 := by
    dsimp only [q]
    have hp1_pos : p - 1 > 0 := by have := hp.1; omega
    have hdm : (L - multiDeg a) % (p - 1) < p - 1 := Nat.mod_lt _ hp1_pos
    have hdeq : (p - 1) * ((L - multiDeg a) / (p - 1)) + (L - multiDeg a) % (p - 1) = L - multiDeg a :=
      Nat.div_add_mod (L - multiDeg a) (p - 1)
    omega
  -- Apply p_mul_delta_zero_of_le ONCE to p^q · hfun!
  have hzero := p_mul_delta_zero_of_le hp hrem_le hpqh (vecBasis hp.pos ⟨k0, hk0⟩) (vecZero p ℓ hp.pos)
  -- Connect nsmul (p^(1+q)) (delta e_{k0} hfun 0) ≡ nsmul p (delta e_{k0} (nsmul (p^q) hfun) 0) ≡ 0!
  dsimp only
  rw [hmd_eq]
  change QPhase.EqMod1 (QPhase.nsmul (p ^ (1 + q)) (delta hp.pos (vecBasis hp.pos ⟨k0, hk0⟩) hfun (vecZero p ℓ hp.pos))) 0
  have hpow_eq : p ^ (1 + q) = p * p ^ q := by
    rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
  rw [hpow_eq]
  have h1 : QPhase.EqMod1
      (QPhase.nsmul (p * p ^ q) (delta hp.pos (vecBasis hp.pos ⟨k0, hk0⟩) hfun (vecZero p ℓ hp.pos)))
      (QPhase.nsmul p (delta hp.pos (vecBasis hp.pos ⟨k0, hk0⟩) (fun y => QPhase.nsmul (p ^ q) (hfun y)) (vecZero p ℓ hp.pos))) := by
    simp only [QPhase.nsmul]
    rw [Int.natCast_mul]
    refine QPhase.eqMod1_trans (QPhase.eqMod1_mul_zsmul (p : Int) (p ^ q : Int) _) ?_
    apply QPhase.eqMod1_zsmul_congr (p : Int)
    dsimp only [delta]
    exact QPhase.eqMod1_zsmul_sub (p ^ q : Int) _ _
  exact QPhase.eqMod1_trans h1 hzero

/-! ## 4. Exact Multivariate Newton Interpolation & Theorem `cgk_lift_exists` -/

/-- Partial truncation `x_{< k}` agrees with `x` on coordinates `< k` and is `0` on coordinates `≥ k`. -/
theorem newton_expansion_from {p ℓ : Nat} (hp : p > 0) :
    ∀ (d k : Nat) (hk : ℓ - k = d) (f : Vec p ℓ → QPhase) (x : Vec p ℓ),
      QPhase.EqMod1 (f x)
        (QPhase.sumList (allVecs p d) (fun aTail =>
          QPhase.nsmul
            (prodNat d (fun r => if h : r < d then binom (x ⟨k + r, by omega⟩).val (aTail ⟨r, h⟩).val else 1))
            (multiDeltaFrom hp (fun i => if hi : k ≤ i.val then aTail ⟨i.val - k, by omega⟩ else ⟨0, hp⟩) k f
              (fun i => if i.val < k then x i else ⟨0, hp⟩)))) := by
  intro d
  induction d with
  | zero =>
    intro k hk f x
    simp only [allVecs, QPhase.sumList, prodNat]
    have hkge : ∀ i : Fin ℓ, i.val < k := fun i => by omega
    have hxeq : (fun i : Fin ℓ => if i.val < k then x i else ⟨0, hp⟩) = x := by
      funext i; simp [hkge i]
    have hmd : multiDeltaFrom hp (fun i => if hi : k ≤ i.val then (fun j => Fin.elim0 j) ⟨i.val - k, by omega⟩ else ⟨0, hp⟩) k f x = f x := by
      unfold multiDeltaFrom
      simp only [show ¬(k < ℓ) by omega, ↓reduceDIte]
    rw [hxeq, hmd]
    exact QPhase.eqMod1_symm (QPhase.eqMod1_trans (QPhase.eqMod1_add_zero _) (QPhase.eqMod1_one_zsmul _))
  | succ m ih =>
    intro k hk f x
    have hkℓ : k < ℓ := by omega
    let x_drop : Vec p ℓ := fun i => if i.val = k then ⟨0, hp⟩ else x i
    have hx_split : x = vecAdd hp x_drop (vecScale hp (x ⟨k, hkℓ⟩).val (vecBasis hp ⟨k, hkℓ⟩)) := by
      funext i; apply Fin.ext
      simp only [vecAdd, vecScale, vecBasis, x_drop]
      by_cases hik : i.val = k
      · have hfin : i = ⟨k, hkℓ⟩ := Fin.ext hik
        rw [hfin]
        simp only [↓reduceIte, Nat.zero_add]
        by_cases hp1 : p = 1
        · subst hp1; have := (x ⟨k, hkℓ⟩).isLt; omega
        · rw [Nat.mod_eq_of_lt (show 1 < p by omega), Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (x _).isLt]
      · have hne : i ≠ ⟨k, hkℓ⟩ := fun h => hik (congrArg Fin.val h)
        simp only [hik, hne, ↓reduceIte, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_eq_of_lt (x i).isLt]
    have h1d : QPhase.EqMod1 (f x)
        (QPhase.sumList (allFin p) (fun ak =>
          QPhase.nsmul (binom (x ⟨k, hkℓ⟩).val ak.val)
            (iterDelta hp (vecBasis hp ⟨k, hkℓ⟩) ak.val f x_drop))) := by
      have hs := shift_eq_binom_iterDelta hp (vecBasis hp ⟨k, hkℓ⟩) f (x ⟨k, hkℓ⟩).val x_drop
      rw [← hx_split] at hs
      -- Pad sumQ ((x k).val + 1) to sumQ p using binom_gt, then convert to sumList (allFin p)!
      have hpad : ∀ n, (x ⟨k, hkℓ⟩).val + 1 ≤ n →
          QPhase.EqMod1
            (QPhase.sumQ ((x ⟨k, hkℓ⟩).val + 1) (fun r => QPhase.nsmul (binom (x ⟨k, hkℓ⟩).val r) (iterDelta hp (vecBasis hp ⟨k, hkℓ⟩) r f x_drop)))
            (QPhase.sumQ n (fun r => QPhase.nsmul (binom (x ⟨k, hkℓ⟩).val r) (iterDelta hp (vecBasis hp ⟨k, hkℓ⟩) r f x_drop))) := by
        intro n hn
        induction n with
        | zero => omega
        | succ t iht =>
          by_cases heq : (x ⟨k, hkℓ⟩).val + 1 = t + 1
          · rw [heq]; exact QPhase.eqMod1_refl _
          · simp only [QPhase.sumQ, binom_gt (show (x ⟨k, hkℓ⟩).val < t by omega)]
            exact QPhase.eqMod1_trans (iht (by omega))
              (QPhase.eqMod1_symm (QPhase.eqMod1_trans
                (QPhase.eqMod1_add_congr (QPhase.eqMod1_refl _) (QPhase.eqMod1_zero_zsmul _))
                (QPhase.eqMod1_add_zero _)))
      have hq := QPhase.eqMod1_trans hs (hpad p (x ⟨k, hkℓ⟩).isLt)
      have hlist := eqMod1_sumQ_eq_sumList_finRange p (fun ak =>
        QPhase.nsmul (binom (x ⟨k, hkℓ⟩).val ak.val) (iterDelta hp (vecBasis hp ⟨k, hkℓ⟩) ak.val f x_drop))
      refine QPhase.eqMod1_trans hq (QPhase.eqMod1_trans (QPhase.eqMod1_sumQ_congr ?_) hlist)
      intro r hr; simp only [hr, ↓reduceDIte]; exact QPhase.eqMod1_refl _
    -- Step 2: Apply IH to each `g := iterDelta e_k ak.val f` at `k + 1` and `x_drop`!
    -- Notice: iterDelta e_k ak.val commutes with multiDeltaFrom (k + 1) because all shifts commute!
    have hcomm_iter : ∀ (v1 v2 : Vec p ℓ) (r1 r2 : Nat) (g : Vec p ℓ → QPhase) (y : Vec p ℓ),
        QPhase.EqMod1 (iterDelta hp v1 r1 (iterDelta hp v2 r2 g) y)
                      (iterDelta hp v2 r2 (iterDelta hp v1 r1 g) y) := by
      intro v1 v2 r1
      have h11 : ∀ (g : Vec p ℓ → QPhase) (y : Vec p ℓ),
          QPhase.EqMod1 (delta hp v1 (delta hp v2 g) y) (delta hp v2 (delta hp v1 g) y) := by
        intro g y; dsimp only [delta]
        have hv : vecAdd hp (vecAdd hp y v1) v2 = vecAdd hp (vecAdd hp y v2) v1 := by
          rw [vecAdd_assoc, vecAdd_comm hp v1 v2, ← vecAdd_assoc]
        rw [hv]
        apply QPhase.eqMod1_of_eqQ
        generalize g (vecAdd hp (vecAdd hp y v2) v1) = A, g (vecAdd hp y v1) = B,
                   g (vecAdd hp y v2) = C, g y = D
        change ((A.num * (B.den : Int) + (-B.num) * (A.den : Int)) * ((C.den * D.den : Nat) : Int) +
                (-(C.num * (D.den : Int) + (-D.num) * (C.den : Int))) * ((A.den * B.den : Nat) : Int)) *
                (((A.den * C.den) * (B.den * D.den) : Nat) : Int) =
               ((A.num * (C.den : Int) + (-C.num) * (A.den : Int)) * ((B.den * D.den : Nat) : Int) +
                (-(B.num * (D.den : Int) + (-D.num) * (B.den : Int))) * ((A.den * C.den : Nat) : Int)) *
                (((A.den * B.den) * (C.den * D.den) : Nat) : Int)
        simp only [Int.natCast_mul]; grind
      have h1r : ∀ (r2 : Nat) (g : Vec p ℓ → QPhase) (y : Vec p ℓ),
          QPhase.EqMod1 (delta hp v1 (iterDelta hp v2 r2 g) y) (iterDelta hp v2 r2 (delta hp v1 g) y) := by
        intro r2
        induction r2 with
        | zero => intro g y; exact QPhase.eqMod1_refl _
        | succ t iht =>
          intro g y
          exact QPhase.eqMod1_trans (h11 _ y) (delta_congr hp v2 (fun z => iht g z) y)
      induction r1 with
      | zero => intro r2 g y; exact QPhase.eqMod1_refl _
      | succ s ihs =>
        intro r2 g y
        exact QPhase.eqMod1_trans (delta_congr hp v1 (fun z => ihs r2 g z) y) (h1r r2 _ y)
    have hcomm_multi : ∀ (d' j : Nat), ℓ - j = d' →
        ∀ (v : Vec p ℓ) (r : Nat) (a' : Vec p ℓ) (g : Vec p ℓ → QPhase) (y : Vec p ℓ),
          QPhase.EqMod1 (multiDeltaFrom hp a' j (iterDelta hp v r g) y)
                        (iterDelta hp v r (multiDeltaFrom hp a' j g) y) := by
      intro d'
      induction d' with
      | zero =>
        intro j hj v r a' g y
        unfold multiDeltaFrom
        simp only [show ¬(j < ℓ) by omega, ↓reduceDIte]
        exact QPhase.eqMod1_refl _
      | succ s ihs =>
        intro j hj v r a' g y
        have hjℓ : j < ℓ := by omega
        unfold multiDeltaFrom
        simp only [hjℓ, ↓reduceDIte]
        have hiter_congr : ∀ (t : Nat) (g1 g2 : Vec p ℓ → QPhase), FunEqMod1 g1 g2 →
            FunEqMod1 (iterDelta hp (vecBasis hp ⟨j, hjℓ⟩) t g1) (iterDelta hp (vecBasis hp ⟨j, hjℓ⟩) t g2) := by
          intro t; induction t with
          | zero => intro _ _ h; exact h
          | succ u ihu => intro _ _ h; exact delta_congr hp _ (ihu _ _ h)
        exact QPhase.eqMod1_trans
          (hiter_congr _ _ _ (fun z => ihs (j + 1) (by omega) v r a' g z) y)
          (hcomm_iter _ v _ r _ y)
    -- Now combine h1d with IH applied at (m, k + 1) to `iterDelta e_k ak.val f` at `x_drop`!
    have hflat : ∀ (xs : List (Fin p)) (g : Fin p → List (Vec p (m + 1))) (F : Vec p (m + 1) → QPhase),
        QPhase.EqMod1 (QPhase.sumList (xs.flatMap g) F)
                      (QPhase.sumList xs (fun a => QPhase.sumList (g a) F)) := by
      intro xs g F; induction xs with
      | nil => exact QPhase.eqMod1_refl 0
      | cons a tl ihtl =>
        simp only [List.flatMap_cons, QPhase.sumList]
        exact QPhase.eqMod1_trans (QPhase.eqMod1_sumList_append _ _ _)
          (QPhase.eqMod1_add_congr (QPhase.eqMod1_refl _) ihtl)
    refine QPhase.eqMod1_trans h1d ?_
    -- Rewrite RHS flatMap
    have hrhs_flat : QPhase.EqMod1
        (QPhase.sumList (allVecs p (m + 1)) (fun aTail =>
          QPhase.nsmul
            (prodNat (m + 1) (fun r => if h : r < m + 1 then binom (x ⟨k + r, by omega⟩).val (aTail ⟨r, h⟩).val else 1))
            (multiDeltaFrom hp (fun i => if hi : k ≤ i.val then aTail ⟨i.val - k, by omega⟩ else ⟨0, hp⟩) k f
              (fun i => if i.val < k then x i else ⟨0, hp⟩))))
        (QPhase.sumList (allFin p) (fun ak =>
          QPhase.sumList (allVecs p m) (fun aRest =>
            QPhase.nsmul (binom (x ⟨k, hkℓ⟩).val ak.val)
              (QPhase.nsmul
                (prodNat m (fun r => if h : r < m then binom (x_drop ⟨k + 1 + r, by omega⟩).val (aRest ⟨r, h⟩).val else 1))
                (multiDeltaFrom hp (fun i => if hi : k + 1 ≤ i.val then aRest ⟨i.val - (k + 1), by omega⟩ else ⟨0, hp⟩) (k + 1)
                  (iterDelta hp (vecBasis hp ⟨k, hkℓ⟩) ak.val f)
                  (fun i => if i.val < k + 1 then x_drop i else ⟨0, hp⟩)))))) := by
      simp only [allVecs]
      refine QPhase.eqMod1_trans (hflat (allFin p) _ _) ?_
      apply QPhase.eqMod1_sumList_congr
      intro ak _
      rw [QPhase.eqMod1_sumList_map]
      apply QPhase.eqMod1_sumList_congr
      intro aRest _
      let aTail : Vec p (m + 1) := fun i => if h : i.val = 0 then ak else aRest ⟨i.val - 1, by omega⟩
      -- 1. Product splits at r = 0!
      have hprod_eq : prodNat (m + 1) (fun r => if h : r < m + 1 then binom (x ⟨k + r, by omega⟩).val (aTail ⟨r, h⟩).val else 1) =
          binom (x ⟨k, hkℓ⟩).val ak.val *
          prodNat m (fun r => if h : r < m then binom (x_drop ⟨k + 1 + r, by omega⟩).val (aRest ⟨r, h⟩).val else 1) := by
        have hsp := prodNat_split ⟨0, Nat.zero_lt_succ m⟩
          (fun r => if h : r < m + 1 then binom (x ⟨k + r, by omega⟩).val (aTail ⟨r, h⟩).val else 1)
        rw [hsp]
        have h0 : (if h : 0 < m + 1 then binom (x ⟨k + 0, by omega⟩).val (aTail ⟨0, h⟩).val else 1) =
                  binom (x ⟨k, hkℓ⟩).val ak.val := by
          simp [aTail]
        rw [h0]; congr 1
        -- Show prodNat (m+1) (r=0 ? 1 : f r) = prodNat m (f (r+1))!
        have hshift : ∀ t (g : Nat → Nat), prodNat (t + 1) (fun r => if r = 0 then 1 else g (r - 1)) = prodNat t g := by
          intro t g; induction t with
          | zero => simp [prodNat]
          | succ s ihs =>
            change prodNat (s + 1) (fun r => if r = 0 then 1 else g (r - 1)) * (if s + 1 = 0 then 1 else g (s + 1 - 1)) =
                   prodNat s g * g s
            rw [ihs]
            simp
        have hrew := hshift m (fun r => if h : r < m then binom (x_drop ⟨k + 1 + r, by omega⟩).val (aRest ⟨r, h⟩).val else 1)
        rw [← hrew]
        apply prodNat_congr
        intro r hr
        by_cases hr0 : r = 0
        · simp [hr0]
        · simp only [hr0, hr, show r - 1 < m by omega, ↓reduceIte, ↓reduceDIte, aTail]
          have hidx1 : k + r = k + 1 + (r - 1) := by omega
          have hne_k : k + 1 + (r - 1) ≠ k := by omega
          simp only [x_drop, hne_k, ↓reduceIte]
          have hfin : (⟨k + r, by omega⟩ : Fin ℓ) = ⟨k + 1 + (r - 1), by omega⟩ := Fin.ext hidx1
          rw [hfin]
      -- 2. Base point agrees: `(i < k+1 ? x_drop i : 0) = (i < k ? x i : 0)`!
      have hbase_eq : (fun i : Fin ℓ => if i.val < k + 1 then x_drop i else ⟨0, hp⟩) =
                      (fun i : Fin ℓ => if i.val < k then x i else ⟨0, hp⟩) := by
        funext i; dsimp only [x_drop]
        by_cases hik : i.val < k
        · simp [hik, show i.val < k + 1 by omega, show i.val ≠ k by omega]
        · by_cases hieq : i.val = k
          · simp [hieq]
          · simp [hik, show ¬(i.val < k + 1) by omega]
      -- 3. MultiDeltaFrom agrees: unfold step k and apply hcomm_multi!
      have hmd_eq : QPhase.EqMod1
          (multiDeltaFrom hp (fun i => if hi : k ≤ i.val then aTail ⟨i.val - k, by omega⟩ else ⟨0, hp⟩) k f
            (fun i => if i.val < k then x i else ⟨0, hp⟩))
          (multiDeltaFrom hp (fun i => if hi : k + 1 ≤ i.val then aRest ⟨i.val - (k + 1), by omega⟩ else ⟨0, hp⟩) (k + 1)
            (iterDelta hp (vecBasis hp ⟨k, hkℓ⟩) ak.val f)
            (fun i => if i.val < k + 1 then x_drop i else ⟨0, hp⟩)) := by
        rw [hbase_eq]
        have hlhs : multiDeltaFrom hp (fun i => if hi : k ≤ i.val then aTail ⟨i.val - k, by omega⟩ else ⟨0, hp⟩) k f =
            iterDelta hp (vecBasis hp ⟨k, hkℓ⟩) ak.val
              (multiDeltaFrom hp (fun i => if hi : k ≤ i.val then aTail ⟨i.val - k, by omega⟩ else ⟨0, hp⟩) (k + 1) f) := by
          have hstep : ∀ (a' : Vec p ℓ), multiDeltaFrom hp a' k f =
              iterDelta hp (vecBasis hp ⟨k, hkℓ⟩) (a' ⟨k, hkℓ⟩).val (multiDeltaFrom hp a' (k + 1) f) := by
            intro a'; rw [multiDeltaFrom]; simp only [hkℓ, ↓reduceDIte]
          rw [hstep]
          simp only [Nat.le_refl, ↓reduceDIte, Nat.sub_self, aTail]
        rw [hlhs]
        have hagree : ∀ (d' j : Nat), ℓ - j = d' → k + 1 ≤ j →
            ∀ (a1 a2 : Vec p ℓ), (∀ i : Fin ℓ, j ≤ i.val → a1 i = a2 i) →
            multiDeltaFrom hp a1 j f = multiDeltaFrom hp a2 j f := by
          intro d'; induction d' with
          | zero =>
            intro j hj _ _ _ _; unfold multiDeltaFrom; simp only [show ¬(j < ℓ) by omega, ↓reduceDIte]
          | succ s ihs =>
            intro j hj hkj a1 a2 ha
            have hjℓ : j < ℓ := by omega
            have hstep : ∀ a', multiDeltaFrom hp a' j f =
                iterDelta hp (vecBasis hp ⟨j, hjℓ⟩) (a' ⟨j, hjℓ⟩).val (multiDeltaFrom hp a' (j + 1) f) := by
              intro a'; rw [multiDeltaFrom]; simp only [hjℓ, ↓reduceDIte]
            rw [hstep a1, hstep a2, ha ⟨j, hjℓ⟩ (Nat.le_refl j),
                ihs (j + 1) (by omega) (by omega) a1 a2 (fun i hi => ha i (by omega))]
        have ha_eq : multiDeltaFrom hp (fun i => if hi : k ≤ i.val then aTail ⟨i.val - k, by omega⟩ else ⟨0, hp⟩) (k + 1) f =
                     multiDeltaFrom hp (fun i => if hi : k + 1 ≤ i.val then aRest ⟨i.val - (k + 1), by omega⟩ else ⟨0, hp⟩) (k + 1) f := by
          apply hagree m (k + 1) (by omega) (Nat.le_refl _)
          intro i hi
          simp only [show k ≤ i.val by omega, hi, ↓reduceDIte, aTail, show i.val - k ≠ 0 by omega]
          have hsub : i.val - k - 1 = i.val - (k + 1) := by omega
          exact congrArg aRest (Fin.ext hsub)
        rw [ha_eq]
        exact QPhase.eqMod1_symm (hcomm_multi m (k + 1) (by omega) (vecBasis hp ⟨k, hkℓ⟩) ak.val _ f _)
      rw [hprod_eq]
      simp only [QPhase.nsmul, Int.natCast_mul]
      refine QPhase.eqMod1_trans (QPhase.eqMod1_mul_zsmul _ _ _) ?_
      apply QPhase.eqMod1_zsmul_congr
      apply QPhase.eqMod1_zsmul_congr
      exact hmd_eq
    refine QPhase.eqMod1_trans ?_ (QPhase.eqMod1_symm hrhs_flat)
    apply QPhase.eqMod1_sumList_congr
    intro ak _
    have hrec := ih (k + 1) (by omega) (iterDelta hp (vecBasis hp ⟨k, hkℓ⟩) ak.val f) x_drop
    refine QPhase.eqMod1_trans (QPhase.eqMod1_zsmul_congr _ hrec) ?_
    exact QPhase.eqMod1_symm (QPhase.eqMod1_sumList_zsmul (allVecs p m) _ _)

/-- **Exact Multivariate Newton Expansion** on `Vec p ℓ`:
`φ(x) ≡ ∑_{a ∈ allVecs p ℓ} binomProd x a · (multiDelta a φ)(0) (mod 1)`. -/
theorem newton_expansion {p ℓ : Nat} (hp : p > 0) (φ : Vec p ℓ → QPhase) (x : Vec p ℓ) :
    QPhase.EqMod1 (φ x)
      (QPhase.sumList (allVecs p ℓ) (fun a =>
        QPhase.nsmul (binomProd x a) (multiDelta hp a φ (vecZero p ℓ hp)))) := by
  have h := newton_expansion_from hp ℓ 0 (Nat.sub_zero ℓ) φ x
  refine QPhase.eqMod1_trans h (QPhase.eqMod1_sumList_congr ?_)
  intro a _
  have ha_eq : (fun i : Fin ℓ => if hi : 0 ≤ i.val then a ⟨i.val - 0, by omega⟩ else ⟨0, hp⟩) = a := by
    funext i; simp
  have hx0 : (fun i : Fin ℓ => if i.val < 0 then x i else ⟨0, hp⟩) = vecZero p ℓ hp := by
    funext i; simp [vecZero]
  have hbp : prodNat ℓ (fun r => if h : r < ℓ then binom (x ⟨0 + r, by omega⟩).val (a ⟨r, h⟩).val else 1) =
             binomProd x a := by
    unfold binomProd
    apply prodNat_congr; intro r hr; simp [hr]
  rw [ha_eq, hx0, hbp]
  exact QPhase.eqMod1_refl _

/--
**First-Principles `p^(ℓ-1)` Lifting Theorem (`cgk_lift_exists`)**:
For every prime `p`, every `ℓ ≥ 1`, every `L ≥ 0`, and every `φ ∈ 𝒞_d^{(L), ℓ}`,
there exists a lifted phase function `tilde_φ : Vec p ℓ → QPhase` such that:
1. `InDiagClifford p ℓ hp.pos (L + (p - 1) * (ℓ - 1)) tilde_φ`, and
2. `∀ x, QPhase.EqMod1 (QPhase.nsmul (p ^ (ℓ - 1)) (tilde_φ x)) (φ x - φ 0)`.
-/
theorem cgk_lift_exists {p ℓ L : Nat} (hp : IsPrime p) (hℓ : ℓ ≥ 1)
    {φ : Vec p ℓ → QPhase} (hφ : InDiagClifford p ℓ hp.pos L φ) :
    ∃ tilde_φ : Vec p ℓ → QPhase,
      InDiagClifford p ℓ hp.pos (L + (p - 1) * (ℓ - 1)) tilde_φ ∧
      ∀ x : Vec p ℓ, QPhase.EqMod1 (QPhase.nsmul (p ^ (ℓ - 1)) (tilde_φ x)) (φ x - φ (vecZero p ℓ hp.pos)) := by
  -- For every a with 1 ≤ multiDeg a ≤ L, newton_coeff_order gives p^m · c_a ≡ 0 (mod 1),
  -- i.e. ∃ r_a : Int, c_a ≡ r_a / p^m (mod 1) (using Classical.choice on the existential witness)!
  have hterm_lift : ∀ a : Vec p ℓ,
      ∃ g_a : Vec p ℓ → QPhase,
        InDiagClifford p ℓ hp.pos (L + (p - 1) * (ℓ - 1)) g_a ∧
        ∀ x : Vec p ℓ, QPhase.EqMod1 (QPhase.nsmul (p ^ (ℓ - 1)) (g_a x))
          (if multiDeg a = 0 then 0 else QPhase.nsmul (binomProd x a) (multiDelta hp.pos a φ (vecZero p ℓ hp.pos))) := by
    intro a
    by_cases hd0 : multiDeg a = 0
    · refine ⟨fun _ => 0, inDiagClifford_zero_fun hp.pos, fun _ => ?_⟩
      simp only [hd0, ↓reduceIte]
      exact QPhase.eqMod1_of_eqQ (by change ((p ^ (ℓ - 1) : Int) * 0) * (1 : Int) = 0 * (1 : Int); grind)
    · by_cases hgt : L < multiDeg a
      · refine ⟨fun _ => 0, inDiagClifford_zero_fun hp.pos, fun x => ?_⟩
        simp only [hd0, ↓reduceIte]
        have hz := multiDelta_zero_of_gt a hgt hφ (vecZero p ℓ hp.pos)
        have hz2 : QPhase.EqMod1 (QPhase.nsmul (binomProd x a) (multiDelta hp.pos a φ (vecZero p ℓ hp.pos))) 0 :=
          QPhase.eqMod1_trans (QPhase.eqMod1_zsmul_congr _ hz)
            (QPhase.eqMod1_of_eqQ (by change ((binomProd x a : Int) * 0) * (1 : Int) = 0 * (1 : Int); grind))
        exact QPhase.eqMod1_trans
          (QPhase.eqMod1_of_eqQ (by change ((p ^ (ℓ - 1) : Int) * 0) * (1 : Int) = 0 * (1 : Int); grind))
          (QPhase.eqMod1_symm hz2)
      · -- 1 ≤ multiDeg a ≤ L!
        let m := 1 + (L - multiDeg a) / (p - 1)
        have hord := newton_coeff_order hp a hφ (by omega) (by omega)
        -- Extract integer r_a from EqMod1 (nsmul (p^m) c_a) 0!
        rw [QPhase.eqMod1_zero_iff] at hord
        obtain ⟨r_a, hr_a⟩ := hord
        -- Check c_a ≡ mkFrac r_a (p^m)!
        let c_a := multiDelta hp.pos a φ (vecZero p ℓ hp.pos)
        have hca_eq : QPhase.EqMod1 c_a (QPhase.mkFrac r_a (p ^ m) (Nat.pow_pos hp.pos)) := by
          apply QPhase.eqMod1_of_eqQ
          change c_a.num * (p ^ m : Int) = r_a * (c_a.den : Int)
          change ((p ^ m : Nat) : Int) * c_a.num = r_a * (c_a.den : Int) at hr_a
          grind
        -- Define g_a x := zsmul r_a (binomPhase a (m + (ℓ - 1)) x)!
        refine ⟨fun x => QPhase.zsmul r_a (binomPhase hp.pos a (m + (ℓ - 1)) x), ?_, ?_⟩
        · apply inDiagClifford_zsmul r_a
          have hm1 : m ≥ 1 := Nat.le_add_right 1 _
          apply inDiagClifford_binomPhase hp _ (m + (ℓ - 1)) a (by omega)
          have hdiv := Nat.mul_div_le (L - multiDeg a) (p - 1)
          have hmul : (p - 1) * (m + (ℓ - 1) - 1) = (p - 1) * ((L - multiDeg a) / (p - 1)) + (p - 1) * (ℓ - 1) := by
            have : m + (ℓ - 1) - 1 = (L - multiDeg a) / (p - 1) + (ℓ - 1) := by dsimp only [m]; omega
            rw [this, Nat.mul_add]
          omega
        · intro x
          simp only [hd0, ↓reduceIte]
          -- p^(ℓ-1) * (r_a * binomProd x a / p^(m + ℓ - 1)) = binomProd x a * (r_a / p^m) ≡ binomProd x a * c_a!
          have h1 : QPhase.EqMod1
              (QPhase.nsmul (p ^ (ℓ - 1)) (QPhase.zsmul r_a (binomPhase hp.pos a (m + (ℓ - 1)) x)))
              (QPhase.nsmul (binomProd x a) (QPhase.mkFrac r_a (p ^ m) (Nat.pow_pos hp.pos))) := by
            apply QPhase.eqMod1_of_eqQ
            change ((p ^ (ℓ - 1) : Nat) : Int) * (r_a * (binomProd x a : Int)) * ((p ^ m : Nat) : Int) =
                   ((binomProd x a : Nat) : Int) * r_a * ((p ^ (m + (ℓ - 1)) : Nat) : Int)
            rw [Nat.pow_add, Int.natCast_mul]
            grind
          exact QPhase.eqMod1_trans h1 (QPhase.eqMod1_zsmul_congr _ (QPhase.eqMod1_symm hca_eq))
  -- Choose g_a for each a via Classical.choose and sum over allVecs p ℓ!
  let G : Vec p ℓ → (Vec p ℓ → QPhase) := fun a => Classical.choose (hterm_lift a)
  have hG_spec : ∀ a, InDiagClifford p ℓ hp.pos (L + (p - 1) * (ℓ - 1)) (G a) ∧
      ∀ x, QPhase.EqMod1 (QPhase.nsmul (p ^ (ℓ - 1)) (G a x))
        (if multiDeg a = 0 then 0 else QPhase.nsmul (binomProd x a) (multiDelta hp.pos a φ (vecZero p ℓ hp.pos))) :=
    fun a => Classical.choose_spec (hterm_lift a)
  refine ⟨fun x => QPhase.sumList (allVecs p ℓ) (fun a => G a x), ?_, ?_⟩
  · exact inDiagClifford_sumList (allVecs p ℓ) (fun a _ => (hG_spec a).1)
  · intro x
    -- nsmul (p^(ℓ-1)) (sumList G) ≡ sumList (if multiDeg a = 0 then 0 else term a)
    -- And the unique a with multiDeg a = 0 is vecZero, whose term is φ 0!
    have h1 := QPhase.eqMod1_trans
      (QPhase.eqMod1_symm (QPhase.eqMod1_sumList_zsmul (allVecs p ℓ) (p ^ (ℓ - 1) : Int) (fun a => G a x)))
      (QPhase.eqMod1_sumList_congr (fun a _ => (hG_spec a).2 x))
    -- Add back the a = vecZero term:
    -- (if multiDeg a = 0 then 0 else T a) + (if a = 0 then φ 0 else 0) ≡ T a!
    have hdeg0_iff : ∀ a : Vec p ℓ, multiDeg a = 0 ↔ a = vecZero p ℓ hp.pos := by
      intro a; constructor
      · intro hd
        funext i; apply Fin.ext
        have hle_i : ∀ m, i.val < m → (a i).val ≤ sumNat m (fun k => if h : k < ℓ then (a ⟨k, h⟩).val else 0) := by
          intro m; induction m with
          | zero => intro hi; omega
          | succ k ih =>
            intro hi; simp only [sumNat]
            by_cases hik : i.val = k
            · have hkℓ : k < ℓ := by omega
              have hfin : (⟨k, hkℓ⟩ : Fin ℓ) = i := Fin.ext hik.symm
              simp only [hkℓ, ↓reduceDIte, hfin]; omega
            · have := ih (by omega); omega
        have := hle_i ℓ i.isLt
        change (a i).val ≤ multiDeg a at this
        simp [vecZero]; omega
      · intro ha; subst ha
        unfold multiDeg
        have h1 : ∀ m, sumNat m (fun i => if h : i < ℓ then (vecZero p ℓ hp.pos ⟨i, h⟩).val else 0) = 0 := by
          intro m; induction m with
          | zero => rfl
          | succ k ih =>
            change sumNat k _ + (if h : k < ℓ then (vecZero p ℓ hp.pos ⟨k, h⟩).val else 0) = 0
            rw [ih]; simp [vecZero]
        exact h1 ℓ
    have hzero_term : QPhase.EqMod1
        (QPhase.nsmul (binomProd x (vecZero p ℓ hp.pos)) (multiDelta hp.pos (vecZero p ℓ hp.pos) φ (vecZero p ℓ hp.pos)))
        (φ (vecZero p ℓ hp.pos)) := by
      have hbp : binomProd x (vecZero p ℓ hp.pos) = 1 := by
        unfold binomProd
        have h1 : ∀ m, prodNat m (fun i => if h : i < ℓ then binom (x ⟨i, h⟩).val (vecZero p ℓ hp.pos ⟨i, h⟩).val else 1) = 1 := by
          intro m; induction m with
          | zero => rfl
          | succ k ih => simp only [prodNat, ih, Nat.one_mul]; by_cases hk : k < ℓ <;> simp [hk, vecZero, binom_zero]
        exact h1 ℓ
      have hmd0 : multiDelta hp.pos (vecZero p ℓ hp.pos) φ = φ := by
        unfold multiDelta
        have hskip : ∀ d k, ℓ - k = d → multiDeltaFrom hp.pos (vecZero p ℓ hp.pos) k φ = φ := by
          intro d; induction d with
          | zero => intro k hk; unfold multiDeltaFrom; simp only [show ¬(k < ℓ) by omega, ↓reduceDIte]
          | succ r ihr =>
            intro k hk; unfold multiDeltaFrom
            simp only [show k < ℓ by omega, ↓reduceDIte, vecZero, iterDelta]
            exact ihr (k + 1) (by omega)
        exact hskip ℓ 0 (Nat.sub_zero ℓ)
      rw [hbp, hmd0]
      exact QPhase.eqMod1_one_zsmul _
    -- Sum of (if multiDeg a = 0 then φ 0 else 0) over allVecs p ℓ equals φ 0!
    have hsum_zero : QPhase.EqMod1
        (QPhase.sumList (allVecs p ℓ) (fun a => if multiDeg a = 0 then φ (vecZero p ℓ hp.pos) else 0))
        (φ (vecZero p ℓ hp.pos)) := by
      have hite := QPhase.eqMod1_sumList_ite_const (allVecs p ℓ) (fun a => decide (multiDeg a = 0)) (φ (vecZero p ℓ hp.pos))
      have hcnt : (allVecs p ℓ).countP (fun a => decide (multiDeg a = 0)) = 1 := by
        have hnod := nodup_allVecs p ℓ
        have hmem := mem_allVecs (vecZero p ℓ hp.pos)
        have haux : ∀ (xs : List (Vec p ℓ)), xs.Nodup → (vecZero p ℓ hp.pos) ∈ xs →
            xs.countP (fun a => decide (multiDeg a = 0)) = 1 := by
          intro xs; induction xs with
          | nil => intro _ hm; simp at hm
          | cons hd tl ihtl =>
            intro hnd hm
            have hnot : hd ∉ tl := (List.nodup_cons.mp hnd).1
            have htlnd : tl.Nodup := (List.nodup_cons.mp hnd).2
            simp only [List.countP_cons]
            by_cases heq : multiDeg hd = 0
            · have hhd0 : hd = vecZero p ℓ hp.pos := (hdeg0_iff hd).mp heq
              subst hhd0
              simp only [heq, decide_true]
              have h0 : tl.countP (fun a => decide (multiDeg a = 0)) = 0 := by
                rw [List.countP_eq_zero]
                intro y hy
                have hne : multiDeg y ≠ 0 := fun h => hnot (((hdeg0_iff y).mp h) ▸ hy)
                simp [hne]
              rw [h0]; simp
            · simp only [decide_eq_false heq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              rcases List.mem_cons.mp hm with rfl | hmt
              · exact absurd ((hdeg0_iff _).mpr rfl) heq
              · exact ihtl htlnd hmt
        exact haux (allVecs p ℓ) hnod hmem
      rw [hcnt] at hite
      refine QPhase.eqMod1_trans (QPhase.eqMod1_sumList_congr ?_) (QPhase.eqMod1_trans hite (QPhase.eqMod1_one_zsmul _))
      intro a _; by_cases ha : multiDeg a = 0 <;> simp [ha, QPhase.eqMod1_refl]
    -- Combine: (sumList_without_0) + φ 0 ≡ sumList_all ≡ φ x => sumList_without_0 ≡ φ x - φ 0!
    have hcomb : QPhase.EqMod1
        (QPhase.sumList (allVecs p ℓ) (fun a => if multiDeg a = 0 then 0 else QPhase.nsmul (binomProd x a) (multiDelta hp.pos a φ (vecZero p ℓ hp.pos))) +
         φ (vecZero p ℓ hp.pos))
        (φ x) := by
      refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (QPhase.eqMod1_refl _) (QPhase.eqMod1_symm hsum_zero)) ?_
      refine QPhase.eqMod1_trans (QPhase.eqMod1_symm (QPhase.eqMod1_sumList_add (allVecs p ℓ) _ _)) ?_
      refine QPhase.eqMod1_trans (QPhase.eqMod1_sumList_congr ?_) (QPhase.eqMod1_symm (newton_expansion hp.pos φ x))
      intro a _
      by_cases hd0 : multiDeg a = 0
      · have ha0 : a = vecZero p ℓ hp.pos := (hdeg0_iff a).mp hd0
        subst ha0
        simp only [hd0, ↓reduceIte]
        exact QPhase.eqMod1_trans (QPhase.eqMod1_zero_add _) (QPhase.eqMod1_symm hzero_term)
      · simp only [hd0, ↓reduceIte]
        exact QPhase.eqMod1_add_zero _
    have hsub := QPhase.eqMod1_sub_congr hcomb (QPhase.eqMod1_refl (φ (vecZero p ℓ hp.pos)))
    exact QPhase.eqMod1_trans h1
      (QPhase.eqMod1_trans (QPhase.eqMod1_symm (QPhase.eqMod1_add_sub_cancel _ _)) hsub)

end CliffordRadon
