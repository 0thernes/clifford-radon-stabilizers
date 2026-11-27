module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import CliffordRadon.NewtonLift

/-!
# Theorem 2: Complete Universal Resolution of Conjecture B.5 (`CliffordRadon/RadonUniversality.lean`)

Solves **Conjecture B.5 of Fechisin, Cooney, Raja, Albert, Williamson, Kawagoe, and Musser**
(`arXiv:2610.00464v1`, Appendix B, Eqs. 117–119) for **every prime `p`**, **every level `k ≥ 1`**,
and **every `ℓ ≥ 1`**, in strictly strengthened form:
- **Zero affine shifts** (`d = 0`),
- **Explicit projective ancilla count** `r = (p^ℓ - 1) / (p - 1) - ℓ`,
- **Abelian on-site stabilizer group** `ℋ ⊆ 𝒢^{(k), n}` uniquely stabilizing the lifted state!

## Main Theorems
- `radon_inversion_identity`: Exact finite-field Radon inversion over `ℙ^{ℓ-1}(𝔽_p)` in `ℚ / ℤ`.
- `conjecture_B5_eq119`: Complete constructive affine-free decomposition of every
  `D[φ] ∈ 𝒞_d^{(L), ℓ}` into `(p^ℓ - 1)/(p - 1)` single-qudit gates in `𝒞_d^{(L), 1}`.
- `conjecture_B5_eq118_abelian`: Complete literal construction of `n = ℓ + n₁ + r` pairwise
  commuting on-site `X𝒞_d^{(k)}` stabilizer generators in `𝒢^{(k), n}` whose **unique**
  simultaneous `+1` eigenstate (up to global scalar) is the lifted state
  `|ψ⟩ = p^{-ℓ/2} ∑_{x ∈ ℤ_p^ℓ} D[φ(x)] |x, M x + c, N x⟩`.
-/

@[expose] public section

namespace CliffordRadon

/-- Decidable equality on finite vectors `Vec p ℓ := Fin ℓ → Fin p`. -/
instance instDecidableEqVec (p ℓ : Nat) : DecidableEq (Vec p ℓ) := fun a b =>
  decidable_of_iff (∀ i : Fin ℓ, a i = b i) ⟨fun h => funext h, fun h i => congrFun h i⟩

/-! ## 1. Projective Space `ℙ^{ℓ-1}(𝔽_p)` and Exact Double Counting -/

/-- Index of the first nonzero coordinate of `w : Vec p ℓ`, scanning from `k` upward. -/
def firstNonzeroFrom {p ℓ : Nat} (w : Vec p ℓ) (k : Nat) : Option (Fin ℓ) :=
  if h : k < ℓ then
    if (w ⟨k, h⟩).val ≠ 0 then some ⟨k, h⟩ else firstNonzeroFrom w (k + 1)
  else none
termination_by ℓ - k

/-- First nonzero coordinate of `w : Vec p ℓ`, or `none` iff `w = 0`. -/
def firstNonzero {p ℓ : Nat} (w : Vec p ℓ) : Option (Fin ℓ) :=
  firstNonzeroFrom w 0

/-- Helper unfolding `firstNonzeroFrom` cleanly. -/
theorem firstNonzeroFrom_lt {p ℓ : Nat} (w : Vec p ℓ) {k : Nat} (hk : k < ℓ) :
    firstNonzeroFrom w k = if (w ⟨k, hk⟩).val ≠ 0 then some ⟨k, hk⟩ else firstNonzeroFrom w (k + 1) := by
  rw [firstNonzeroFrom]; simp only [hk, ↓reduceDIte]

theorem firstNonzeroFrom_ge {p ℓ : Nat} (w : Vec p ℓ) {k : Nat} (hk : ¬(k < ℓ)) :
    firstNonzeroFrom w k = none := by
  rw [firstNonzeroFrom]; simp only [hk, ↓reduceDIte]

theorem firstNonzeroFrom_some_spec {p ℓ : Nat} (w : Vec p ℓ) (k : Nat) (j : Fin ℓ)
    (h : firstNonzeroFrom w k = some j) :
    k ≤ j.val ∧ (w j).val ≠ 0 ∧ ∀ i : Fin ℓ, k ≤ i.val → i.val < j.val → (w i).val = 0 := by
  suffices hgo : ∀ d k, ℓ - k = d → firstNonzeroFrom w k = some j →
      k ≤ j.val ∧ (w j).val ≠ 0 ∧ ∀ i : Fin ℓ, k ≤ i.val → i.val < j.val → (w i).val = 0 by
    exact hgo (ℓ - k) k rfl h
  intro d
  induction d with
  | zero =>
    intro k hk hsome
    rw [firstNonzeroFrom_ge w (by omega)] at hsome
    cases hsome
  | succ m ih =>
    intro k hk hsome
    have hkℓ : k < ℓ := by omega
    rw [firstNonzeroFrom_lt w hkℓ] at hsome
    by_cases hwk : (w ⟨k, hkℓ⟩).val ≠ 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hwk)] at hsome
      simp only [Option.some.injEq] at hsome
      subst hsome
      exact ⟨Nat.le_refl k, hwk, fun i hi1 hi2 => by dsimp only at hi2; omega⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hwk)] at hsome
      obtain ⟨h1, h2, h3⟩ := ih (k + 1) (by omega) hsome
      refine ⟨by omega, h2, fun i hi1 hi2 => ?_⟩
      by_cases hik : i.val = k
      · have hfin : i = ⟨k, hkℓ⟩ := Fin.ext hik
        rw [hfin]; omega
      · exact h3 i (by omega) hi2

theorem firstNonzeroFrom_none_iff {p ℓ : Nat} (w : Vec p ℓ) (k : Nat) :
    firstNonzeroFrom w k = none ↔ ∀ i : Fin ℓ, k ≤ i.val → (w i).val = 0 := by
  suffices hgo : ∀ d k, ℓ - k = d →
      (firstNonzeroFrom w k = none ↔ ∀ i : Fin ℓ, k ≤ i.val → (w i).val = 0) by
    exact hgo (ℓ - k) k rfl
  intro d
  induction d with
  | zero =>
    intro k hk
    rw [firstNonzeroFrom_ge w (by omega)]
    exact ⟨fun _ i hi => by omega, fun _ => rfl⟩
  | succ m ih =>
    intro k hk
    have hkℓ : k < ℓ := by omega
    rw [firstNonzeroFrom_lt w hkℓ]
    by_cases hwk : (w ⟨k, hkℓ⟩).val ≠ 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hwk)]
      simp only [reduceCtorEq, false_iff]
      intro hall; exact hwk (hall ⟨k, hkℓ⟩ (Nat.le_refl k))
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hwk), ih (k + 1) (by omega)]
      constructor
      · intro hall i hi
        by_cases hik : i.val = k
        · have hfin : i = ⟨k, hkℓ⟩ := Fin.ext hik
          rw [hfin]; omega
        · exact hall i (by omega)
      · intro hall i hi; exact hall i (by omega)

theorem firstNonzero_none_iff {p ℓ : Nat} (hp : p > 0) (w : Vec p ℓ) :
    firstNonzero w = none ↔ w = vecZero p ℓ hp := by
  unfold firstNonzero
  rw [firstNonzeroFrom_none_iff]
  constructor
  · intro hall; funext i; apply Fin.ext; simp [vecZero, hall i (Nat.zero_le _)]
  · intro h i _; rw [h]; rfl

/-- Canonical projective direction predicate: first nonzero entry equals `1`. -/
def isProjDir {p ℓ : Nat} (w : Vec p ℓ) : Bool :=
  match firstNonzero w with
  | none => false
  | some j => decide ((w j).val = 1)

/-- Canonical list of all `(p^ℓ - 1)/(p - 1)` projective directions in `ℙ^{ℓ-1}(𝔽_p)`. -/
def projDirs (p ℓ : Nat) : List (Vec p ℓ) :=
  (allVecs p ℓ).filter isProjDir

theorem nodup_projDirs (p ℓ : Nat) : (projDirs p ℓ).Nodup :=
  nodup_filter_aux _ (nodup_allVecs p ℓ)

theorem projDir_has_pivot {p ℓ : Nat} {w : Vec p ℓ} (hw : isProjDir w = true) :
    ∃ j0 : Fin ℓ, (w j0).val = 1 ∧ (w j0).val ≠ 0 := by
  unfold isProjDir at hw
  cases hfn : firstNonzero w with
  | none => rw [hfn] at hw; simp at hw
  | some j =>
    rw [hfn] at hw
    simp only [decide_eq_true_eq] at hw
    exact ⟨j, hw, by omega⟩

/-- Scaling a vector by a nonzero `c ∈ {1, ..., p-1}` preserves `firstNonzero`. -/
theorem firstNonzero_vecScale {p ℓ : Nat} (hp : IsPrime p) (c : Nat) (hc0 : c > 0) (hcp : c < p)
    (w : Vec p ℓ) :
    firstNonzero (vecScale hp.pos c w) = firstNonzero w := by
  have hnz_iff : ∀ i : Fin ℓ, ((vecScale hp.pos c w) i).val ≠ 0 ↔ (w i).val ≠ 0 := by
    intro i; simp only [vecScale]
    constructor
    · intro h hwi; rw [hwi, Nat.mul_zero, Nat.zero_mod] at h; exact h rfl
    · intro hwi h0
      have hdvd : p ∣ c * (w i).val := Nat.dvd_of_mod_eq_zero h0
      rcases hp.dvd_mul hdvd with hpc | hpw
      · have := Nat.le_of_dvd hc0 hpc; omega
      · have := Nat.le_of_dvd (by omega) hpw; have := (w i).isLt; omega
  suffices hgo : ∀ d k, ℓ - k = d →
      firstNonzeroFrom (vecScale hp.pos c w) k = firstNonzeroFrom w k by
    exact hgo ℓ 0 (Nat.sub_zero ℓ)
  intro d
  induction d with
  | zero =>
    intro k hk
    rw [firstNonzeroFrom_ge _ (by omega), firstNonzeroFrom_ge _ (by omega)]
  | succ m ih =>
    intro k hk
    have hkℓ : k < ℓ := by omega
    rw [firstNonzeroFrom_lt _ hkℓ, firstNonzeroFrom_lt _ hkℓ]
    by_cases hwk : (w ⟨k, hkℓ⟩).val ≠ 0
    · have hsc : ((vecScale hp.pos c w) ⟨k, hkℓ⟩).val ≠ 0 := (hnz_iff _).mpr hwk
      rw [ite_eq_left_of_eq_true _ _ (eq_true hsc), ite_eq_left_of_eq_true _ _ (eq_true hwk)]
    · have hsc : ¬(((vecScale hp.pos c w) ⟨k, hkℓ⟩).val ≠ 0) := fun h => hwk ((hnz_iff _).mp h)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsc), ite_eq_right_of_eq_false _ _ (eq_false hwk)]
      exact ih (k + 1) (by omega)

/-- Scaling a vector scales its dot product modulo `p`. -/
theorem vecDot_scale_left {p ℓ : Nat} (hp : p > 0) (c : Nat) (w z : Vec p ℓ) :
    (vecDot hp (vecScale hp c w) z).val = (c * (vecDot hp w z).val) % p := by
  simp only [vecDot, vecScale]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← sumNat_mul_left]
  have hgo : ∀ n, sumNat n (fun i => if h : i < ℓ then (c * (w ⟨i, h⟩).val % p) * (z ⟨i, h⟩).val else 0) % p =
      sumNat n (fun i => c * (if h : i < ℓ then (w ⟨i, h⟩).val * (z ⟨i, h⟩).val else 0)) % p := by
    intro n; induction n with
    | zero => rfl
    | succ k ih =>
      simp only [sumNat]
      rw [Nat.add_mod, ih, ← Nat.add_mod]
      by_cases hk : k < ℓ
      · simp only [hk, ↓reduceDIte]
        rw [Nat.add_mod _ ((c * (w ⟨k, hk⟩).val % p) * _), Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
            Nat.mul_assoc, ← Nat.add_mod]
      · simp only [hk, ↓reduceDIte, Nat.mul_zero]
  exact hgo ℓ

/-- Dot product is symmetric: `w · z = z · w`. -/
theorem vecDot_comm {p ℓ : Nat} (hp : p > 0) (w z : Vec p ℓ) :
    vecDot hp w z = vecDot hp z w := by
  apply Fin.ext; simp only [vecDot]
  congr 1
  apply sumNat_congr; intro i _
  by_cases hi : i < ℓ
  · simp only [hi, ↓reduceDIte, Nat.mul_comm]
  · simp only [hi, ↓reduceDIte]

/-- Hyperplane cardinality lemma: for prime `p`, `ℓ ≥ 1`, nonzero `z : Vec p ℓ`,
the number of `v ∈ allVecs p ℓ` with `v · z = 0` is `p ^ (ℓ - 1)`. -/
theorem count_allVecs_ortho_nonzero {p ℓ : Nat} (hp : IsPrime p) (hℓ : ℓ ≥ 1)
    (z : Vec p ℓ) (j0 : Fin ℓ) (hz : (z j0).val ≠ 0) :
    ((allVecs p ℓ).filter (fun v => decide (vecDot hp.pos v z = ⟨0, hp.pos⟩))).length = p ^ (ℓ - 1) := by
  -- Reuse the exact hyperplane bijection from OrbitDrop.lean with w = z, u = 0!
  -- Actually even simpler: compare sumList of constant 1? No, use List.Perm length directly!
  let inv0 : Nat := modInv p (z j0).val
  have hinv : inv0 < p ∧ ((z j0).val * inv0) % p = 1 := modInv_spec hp (by omega) (z j0).isLt
  let otherIdx : List (Fin ℓ) := (List.finRange ℓ).filter (fun j => decide (j ≠ j0))
  have hother_nodup : otherIdx.Nodup := nodup_filter_aux _ (List.nodup_finRange ℓ)
  have hother_mem : ∀ j : Fin ℓ, j ∈ otherIdx ↔ j ≠ j0 := by
    intro j; simp [otherIdx, List.mem_filter, List.mem_finRange]
  have hother_len : otherIdx.length = ℓ - 1 := by
    have hcount := length_filter_add_not_aux (List.finRange ℓ) (fun j => decide (j ≠ j0))
    have hnot : ((List.finRange ℓ).filter (fun j => !decide (j ≠ j0))) = [j0] := by
      have hnod := nodup_filter_aux (fun j => !decide (j ≠ j0)) (List.nodup_finRange ℓ)
      have hmem : ∀ x, x ∈ ((List.finRange ℓ).filter (fun j => !decide (j ≠ j0))) ↔ x ∈ [j0] := by
        intro x; simp [List.mem_filter, List.mem_finRange]
      exact List.Perm.eq_singleton ((List.perm_ext_iff_of_nodup hnod (by simp)).mpr hmem)
    rw [hnot, List.length_finRange] at hcount
    simp only [List.length_singleton] at hcount
    change otherIdx.length + 1 = ℓ at hcount; omega
  -- Explicit bijection between `allVecs p otherIdx.length` and `hyper`:
  -- Given `cs : Vec p otherIdx.length`, build `v` with `v (otherIdx[r]) = cs r`,
  -- and `v j0 = (p - inv0 * (sum_{i ≠ j0} z[i] * v[i]) % p) % p`!
  let hyper := (allVecs p ℓ).filter (fun v => decide (vecDot hp.pos v z = ⟨0, hp.pos⟩))
  let partialVec : Vec p otherIdx.length → Vec p ℓ := fun cs i =>
    if h : i = j0 then ⟨0, hp.pos⟩
    else if hr : otherIdx.idxOf i < otherIdx.length then cs ⟨otherIdx.idxOf i, hr⟩
    else ⟨0, hp.pos⟩
  let fwd : Vec p otherIdx.length → Vec p ℓ := fun cs i =>
    if i = j0 then
      let S := (vecDot hp.pos z (partialVec cs)).val
      ⟨(p - (inv0 * S) % p) % p, Nat.mod_lt _ hp.pos⟩
    else partialVec cs i
  let bwd : Vec p ℓ → Vec p otherIdx.length := fun v r => v (otherIdx[r.val]'r.isLt)
  -- Helper: idxOf of getElem in a Nodup list equals r!
  have hidxOf_get : ∀ (xs : List (Fin ℓ)), xs.Nodup → ∀ (r : Nat) (hr : r < xs.length),
      xs.idxOf (xs[r]'hr) = r := by
    intro xs; induction xs with
    | nil => intro _ r hr; simp at hr
    | cons a tl ihtl =>
      intro hnd r hr
      have ha_not : a ∉ tl := (List.nodup_cons.mp hnd).1
      have htl_nd : tl.Nodup := (List.nodup_cons.mp hnd).2
      cases r with
      | zero => simp [List.idxOf_cons_self]
      | succ k =>
        simp only [List.getElem_cons_succ]
        have hktl : k < tl.length := by simp only [List.length_cons] at hr; omega
        have hne : a ≠ tl[k]'hktl := fun h => ha_not (h ▸ List.getElem_mem hktl)
        have hbeq : (a == tl[k]'hktl) = false := by
          cases hb : (a == tl[k]'hktl)
          · rfl
          · exfalso; exact hne (beq_iff_eq.mp hb)
        simp only [List.idxOf_cons, hbeq]
        exact congrArg Nat.succ (ihtl htl_nd k hktl)
  have hget_idxOf : ∀ (xs : List (Fin ℓ)) (x : Fin ℓ) (hx : x ∈ xs),
      ∃ hr : xs.idxOf x < xs.length, xs[xs.idxOf x]'hr = x := by
    intro xs x hx
    exact ⟨List.idxOf_lt_length_of_mem hx, List.getElem_idxOf _⟩
  -- Prove bijection properties and conclude Perm → length = p^(ℓ - 1)!
  have hleft : ∀ cs, bwd (fwd cs) = cs := by
    intro cs; funext r; apply Fin.ext
    have hne : otherIdx[r.val]'r.isLt ≠ j0 := (hother_mem _).mp (List.getElem_mem r.isLt)
    simp only [bwd, fwd, partialVec, hne, ↓reduceDIte, ↓reduceIte]
    rw [hidxOf_get otherIdx hother_nodup r.val r.isLt]
    simp only [r.isLt, ↓reduceDIte]
  have hfwd_mem : ∀ cs, fwd cs ∈ hyper := by
    intro cs
    simp only [hyper, List.mem_filter, decide_eq_true_eq]
    refine ⟨mem_allVecs _, ?_⟩
    rw [vecDot_comm]
    apply Fin.ext
    -- Split vecDot z (fwd cs) at j0!
    have hsplit : ∀ (v : Vec p ℓ) (n : Nat),
        sumNat n (fun k => if h : k < ℓ then (z ⟨k, h⟩).val * (v ⟨k, h⟩).val else 0) =
        sumNat n (fun k => if h : k < ℓ then (if ⟨k, h⟩ = j0 then 0 else (z ⟨k, h⟩).val * (v ⟨k, h⟩).val) else 0) +
        (if j0.val < n then (z j0).val * (v j0).val else 0) := by
      intro v n; induction n with
      | zero => simp [sumNat]
      | succ k ihk =>
        simp only [sumNat, ihk]
        by_cases hkℓ : k < ℓ
        · simp only [hkℓ, ↓reduceDIte]
          by_cases hkj : k = j0.val
          · have hfin : (⟨k, hkℓ⟩ : Fin ℓ) = j0 := Fin.ext hkj
            simp only [hfin, ↓reduceIte, show ¬(j0.val < k) by omega, show j0.val < k + 1 by omega]
          · have hne : (⟨k, hkℓ⟩ : Fin ℓ) ≠ j0 := fun h => hkj (congrArg Fin.val h)
            simp only [hne, ↓reduceIte, show (j0.val < k + 1) ↔ (j0.val < k) by omega]; omega
        · simp only [hkℓ, ↓reduceDIte, show j0.val < k by omega, show j0.val < k + 1 by omega, ↓reduceIte]; omega
    have hrest : sumNat ℓ (fun k => if h : k < ℓ then (if ⟨k, h⟩ = j0 then 0 else (z ⟨k, h⟩).val * (fwd cs ⟨k, h⟩).val) else 0) =
        sumNat ℓ (fun k => if h : k < ℓ then (z ⟨k, h⟩).val * (partialVec cs ⟨k, h⟩).val else 0) := by
      apply sumNat_congr; intro k hk
      simp only [hk, ↓reduceDIte]
      by_cases hfin : (⟨k, hk⟩ : Fin ℓ) = j0
      · simp [hfin, partialVec]
      · simp [hfin, fwd]
    simp only [vecDot]
    rw [hsplit (fwd cs) ℓ, hrest]
    simp only [j0.isLt, ↓reduceIte, fwd]
    let Sfull := sumNat ℓ (fun k => if h : k < ℓ then (z ⟨k, h⟩).val * (partialVec cs ⟨k, h⟩).val else 0)
    change (Sfull + (z j0).val * ((p - (inv0 * (Sfull % p)) % p) % p)) % p = 0
    have hS : (Sfull + (z j0).val * ((p - (inv0 * (Sfull % p)) % p) % p)) % p =
              (Sfull % p + (z j0).val * ((p - (inv0 * (Sfull % p)) % p) % p)) % p := by
      rw [Nat.mod_add_mod]
    rw [hS]
    generalize hSdef : Sfull % p = S
    have hSlt : S < p := hSdef ▸ Nat.mod_lt _ hp.pos
    have hinvS : ((z j0).val * ((inv0 * S) % p)) % p = S := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod, hinv.2,
          Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hSlt]
    have hlt_is : (inv0 * S) % p < p := Nat.mod_lt _ hp.pos
    by_cases h0 : (inv0 * S) % p = 0
    · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.mul_zero, Nat.add_zero]
      rw [h0, Nat.mul_zero, Nat.zero_mod] at hinvS
      rw [← hinvS, Nat.zero_mod]
    · rw [Nat.mod_eq_of_lt (show p - (inv0 * S) % p < p by omega)]
      have hadd_p : (S + (z j0).val * (p - (inv0 * S) % p) + (z j0).val * ((inv0 * S) % p)) % p =
                    (S + (z j0).val * p) % p := by
        congr 1
        have : (z j0).val * (p - (inv0 * S) % p) + (z j0).val * ((inv0 * S) % p) = (z j0).val * p := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        omega
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hSlt] at hadd_p
      have hadd_p2 : ((S + (z j0).val * (p - (inv0 * S) % p)) % p + ((z j0).val * ((inv0 * S) % p)) % p) % p = S := by
        rw [← Nat.add_mod, hadd_p]
      rw [hinvS] at hadd_p2
      have h0eq : (S + (z j0).val * (p - (inv0 * S) % p)) % p = 0 := by
        apply mod_add_cancel (S := S) hp.pos (Nat.mod_lt _ hp.pos) hp.pos
        rw [Nat.add_comm S _, hadd_p2, Nat.add_zero, Nat.mod_eq_of_lt hSlt]
      exact h0eq
  have hright : ∀ v ∈ hyper, fwd (bwd v) = v := by
    intro v hv
    simp only [hyper, List.mem_filter, decide_eq_true_eq] at hv
    have hagree : ∀ i : Fin ℓ, i ≠ j0 → fwd (bwd v) i = v i := by
      intro i hi
      have him : i ∈ otherIdx := (hother_mem i).mpr hi
      obtain ⟨hr, hget⟩ := hget_idxOf otherIdx i him
      apply Fin.ext
      simp only [fwd, partialVec, bwd, hi, ↓reduceIte, ↓reduceDIte, hr, hget]
    -- Both `fwd (bwd v)` and `v` have dot product 0 with `z` and agree on all `i ≠ j0`!
    have hdot1 : (vecDot hp.pos z (fwd (bwd v))).val = 0 := by
      have hm := hfwd_mem (bwd v)
      simp only [hyper, List.mem_filter, decide_eq_true_eq] at hm
      rw [vecDot_comm]; exact congrArg Fin.val hm.2
    have hdot2 : (vecDot hp.pos z v).val = 0 := by
      rw [vecDot_comm]; exact congrArg Fin.val hv.2
    funext i
    by_cases hi : i = j0
    · rw [hi]
      apply Fin.ext
      have hsplit : ∀ (u : Vec p ℓ) (n : Nat),
          sumNat n (fun k => if h : k < ℓ then (z ⟨k, h⟩).val * (u ⟨k, h⟩).val else 0) =
          sumNat n (fun k => if h : k < ℓ then (if ⟨k, h⟩ = j0 then 0 else (z ⟨k, h⟩).val * (u ⟨k, h⟩).val) else 0) +
          (if j0.val < n then (z j0).val * (u j0).val else 0) := by
        intro u n; induction n with
        | zero => simp [sumNat]
        | succ k ihk =>
          simp only [sumNat, ihk]
          by_cases hkℓ : k < ℓ
          · simp only [hkℓ, ↓reduceDIte]
            by_cases hkj : k = j0.val
            · have hfin : (⟨k, hkℓ⟩ : Fin ℓ) = j0 := Fin.ext hkj
              simp only [hfin, ↓reduceIte, show ¬(j0.val < k) by omega, show j0.val < k + 1 by omega]
            · have hne : (⟨k, hkℓ⟩ : Fin ℓ) ≠ j0 := fun h => hkj (congrArg Fin.val h)
              simp only [hne, ↓reduceIte, show (j0.val < k + 1) ↔ (j0.val < k) by omega]; omega
          · simp only [hkℓ, ↓reduceDIte, show j0.val < k by omega, show j0.val < k + 1 by omega, ↓reduceIte]; omega
      have hrest_eq :
          sumNat ℓ (fun k => if h : k < ℓ then (if ⟨k, h⟩ = j0 then 0 else (z ⟨k, h⟩).val * (fwd (bwd v) ⟨k, h⟩).val) else 0) =
          sumNat ℓ (fun k => if h : k < ℓ then (if ⟨k, h⟩ = j0 then 0 else (z ⟨k, h⟩).val * (v ⟨k, h⟩).val) else 0) := by
        apply sumNat_congr; intro k hk; simp only [hk, ↓reduceDIte]
        by_cases hfin : (⟨k, hk⟩ : Fin ℓ) = j0
        · simp [hfin]
        · simp only [hfin, ↓reduceIte, hagree ⟨k, hk⟩ hfin]
      have hdeq : (vecDot hp.pos z (fwd (bwd v))).val = (vecDot hp.pos z v).val := by rw [hdot1, hdot2]
      simp only [vecDot] at hdeq
      rw [hsplit (fwd (bwd v)) ℓ, hsplit v ℓ, hrest_eq] at hdeq
      simp only [j0.isLt, ↓reduceIte] at hdeq
      have hcancel : ((z j0).val * (fwd (bwd v) j0).val) % p = ((z j0).val * (v j0).val) % p := by
        let S := sumNat ℓ (fun k => if h : k < ℓ then if ⟨k, h⟩ = j0 then 0 else (z ⟨k, h⟩).val * (v ⟨k, h⟩).val else 0)
        apply mod_add_cancel (S := S) hp.pos (Nat.mod_lt _ hp.pos) (Nat.mod_lt _ hp.pos)
        rw [Nat.add_mod_mod, Nat.add_mod_mod]; exact hdeq
      have hmul_inv : (inv0 * (((z j0).val * (fwd (bwd v) j0).val) % p)) % p =
                      (inv0 * (((z j0).val * (v j0).val) % p)) % p :=
        congrArg (fun t => (inv0 * t) % p) hcancel
      rw [Nat.mul_mod_mod, Nat.mul_mod_mod, ← Nat.mul_assoc, ← Nat.mul_assoc,
          Nat.mul_mod (inv0 * (z j0).val), Nat.mul_mod (inv0 * (z j0).val),
          Nat.mul_comm inv0, hinv.2, Nat.one_mul, Nat.one_mul, Nat.mod_mod, Nat.mod_mod,
          Nat.mod_eq_of_lt (fwd (bwd v) j0).isLt, Nat.mod_eq_of_lt (v j0).isLt] at hmul_inv
      exact hmul_inv
    · exact hagree i hi
  -- Now (allVecs p otherIdx.length).map fwd is a Perm of hyper!
  have hnod_map : ((allVecs p otherIdx.length).map fwd).Nodup := by
    apply nodup_map_inj_on (nodup_allVecs p otherIdx.length)
    intro a1 _ a2 _ heq
    have := congrArg bwd heq; rw [hleft, hleft] at this; exact this
  have hnod_hyp : hyper.Nodup := nodup_filter_aux _ (nodup_allVecs p ℓ)
  have hmem_iff : ∀ v, v ∈ (allVecs p otherIdx.length).map fwd ↔ v ∈ hyper := by
    intro v; constructor
    · intro hv; rw [List.mem_map] at hv; obtain ⟨cs, _, rfl⟩ := hv; exact hfwd_mem cs
    · intro hv; rw [List.mem_map]; exact ⟨bwd v, mem_allVecs _, hright v hv⟩
  have hperm := (List.perm_ext_iff_of_nodup hnod_map hnod_hyp).mpr hmem_iff
  have hlen := List.Perm.length_eq hperm
  rw [List.length_map, length_allVecs, hother_len] at hlen
  exact hlen.symm

/-- Exact projective orthogonality counting theorem!
- `(p - 1) * |ℙ^{ℓ-1}(𝔽_p)| = p^ℓ - 1`, and
- For every nonzero `z ∈ 𝔽_p^ℓ`, `(p - 1) * |{w ∈ ℙ^{ℓ-1}(𝔽_p) : w · z = 0}| = p^(ℓ - 1) - 1`. -/
theorem count_projDirs_ortho {p ℓ : Nat} (hp : IsPrime p) (hℓ : ℓ ≥ 1) (z : Vec p ℓ) :
    (p - 1) * ((projDirs p ℓ).countP (fun w => decide (vecDot hp.pos w z = ⟨0, hp.pos⟩))) =
      if z = vecZero p ℓ hp.pos then p ^ ℓ - 1 else p ^ (ℓ - 1) - 1 := by
  -- Bijection between `{1..p-1} × (projDirs.filter ortho)` and `(allVecs.filter (v ≠ 0 ∧ ortho))`!
  let nonzeroScalars : List Nat := (List.range (p - 1)).map (· + 1)
  let projOrtho := (projDirs p ℓ).filter (fun w => decide (vecDot hp.pos w z = ⟨0, hp.pos⟩))
  let allNonzeroOrtho := (allVecs p ℓ).filter (fun v => decide (firstNonzero v ≠ none) && decide (vecDot hp.pos v z = ⟨0, hp.pos⟩))
  have hlen_proj : projOrtho.length = (projDirs p ℓ).countP (fun w => decide (vecDot hp.pos w z = ⟨0, hp.pos⟩)) := by
    rw [List.countP_eq_length_filter]
  -- Pairs list `nonzeroScalars × projOrtho`
  let pairs : List (Nat × Vec p ℓ) := nonzeroScalars.flatMap (fun c => projOrtho.map (fun w => (c, w)))
  have hpairs_len : pairs.length = (p - 1) * projOrtho.length := by
    simp only [pairs, List.length_flatMap, List.length_map]
    have hsum : ∀ (xs : List Nat) (k : Nat), (xs.map (fun _ => k)).sum = xs.length * k := by
      intro xs k; induction xs with
      | nil => simp
      | cons _ tl ih => simp [ih, Nat.add_mul, Nat.one_mul]; omega
    rw [hsum]
    simp [nonzeroScalars]
  have hsc_nodup : nonzeroScalars.Nodup := by
    apply nodup_map_inj_on List.nodup_range
    intro a _ b _ h; omega
  have hpairs_nodup : pairs.Nodup := by
    apply nodup_flatMap_aux hsc_nodup
    · intro c _
      apply nodup_map_inj_on (nodup_filter_aux _ (nodup_projDirs p ℓ))
      intro w1 _ w2 _ h; exact congrArg Prod.snd h
    · intro c1 _ c2 _ hne y hy1 hy2
      rw [List.mem_map] at hy1 hy2
      obtain ⟨_, _, rfl⟩ := hy1
      obtain ⟨_, _, h2⟩ := hy2
      exact hne (congrArg Prod.fst h2).symm
  let fwd : Nat × Vec p ℓ → Vec p ℓ := fun cw => vecScale hp.pos cw.1 cw.2
  let bwd : Vec p ℓ → Nat × Vec p ℓ := fun v =>
    match firstNonzero v with
    | none => (1, v)
    | some j => ((v j).val, vecScale hp.pos (modInv p (v j).val) v)
  have hmem_sc : ∀ c, c ∈ nonzeroScalars ↔ 1 ≤ c ∧ c < p := by
    intro c; simp only [nonzeroScalars, List.mem_map, List.mem_range]
    have hp2 := hp.1
    constructor
    · rintro ⟨k, hk, rfl⟩; omega
    · rintro ⟨h1, h2⟩; exact ⟨c - 1, by omega, by omega⟩
  have hvecScale_mul : ∀ c1 c2 (v : Vec p ℓ),
      vecScale hp.pos c1 (vecScale hp.pos c2 v) = vecScale hp.pos ((c1 * c2) % p) v := by
    intro c1 c2 v; funext i; apply Fin.ext
    simp only [vecScale]
    rw [Nat.mul_mod_mod, Nat.mod_mul_mod, Nat.mul_assoc]
  have hvecScale_one : ∀ (v : Vec p ℓ), vecScale hp.pos 1 v = v := by
    intro v; funext i; apply Fin.ext
    simp only [vecScale, Nat.one_mul, Nat.mod_eq_of_lt (v i).isLt]
  have hleft : ∀ cw ∈ pairs, bwd (fwd cw) = cw := by
    intro ⟨c, w⟩ hcw
    simp only [pairs, List.mem_flatMap, List.mem_map] at hcw
    obtain ⟨c', hc', w', hw', hEq⟩ := hcw
    have hc_eq : c = c' := (congrArg Prod.fst hEq).symm
    have hw_eq : w = w' := (congrArg Prod.snd hEq).symm
    subst hc_eq; subst hw_eq
    have hc_b : 1 ≤ c ∧ c < p := (hmem_sc c).mp hc'
    have hw_proj : isProjDir w = true := (List.mem_filter.mp (List.mem_filter.mp hw').1).2
    have hfn_sc : firstNonzero (vecScale hp.pos c w) = firstNonzero w :=
      firstNonzero_vecScale hp c (by omega) hc_b.2 w
    unfold bwd fwd
    dsimp only
    rw [hfn_sc]
    unfold isProjDir at hw_proj
    cases hfn : firstNonzero w with
    | none => rw [hfn] at hw_proj; simp at hw_proj
    | some j =>
      rw [hfn] at hw_proj
      simp only [decide_eq_true_eq] at hw_proj
      dsimp only
      have hval : (vecScale hp.pos c w j).val = c := by
        simp only [vecScale, hw_proj, Nat.mul_one, Nat.mod_eq_of_lt hc_b.2]
      rw [hval, hvecScale_mul]
      have hinv := modInv_spec hp (by omega) hc_b.2
      rw [Nat.mul_comm (modInv p c) c, hinv.2, hvecScale_one]
  have hfwd_mem : ∀ cw ∈ pairs, fwd cw ∈ allNonzeroOrtho := by
    intro ⟨c, w⟩ hcw
    simp only [pairs, List.mem_flatMap, List.mem_map] at hcw
    obtain ⟨c', hc', w', hw', hEq⟩ := hcw
    have hc_eq : c = c' := (congrArg Prod.fst hEq).symm
    have hw_eq : w = w' := (congrArg Prod.snd hEq).symm
    subst hc_eq; subst hw_eq
    have hc_b : 1 ≤ c ∧ c < p := (hmem_sc c).mp hc'
    have hw_f1 := List.mem_filter.mp hw'
    have hw_proj : isProjDir w = true := (List.mem_filter.mp hw_f1.1).2
    have hw_dot : vecDot hp.pos w z = ⟨0, hp.pos⟩ := by simpa only [decide_eq_true_eq] using hw_f1.2
    simp only [allNonzeroOrtho, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, fwd]
    refine ⟨mem_allVecs _, ?_, ?_⟩
    · rw [firstNonzero_vecScale hp c (by omega) hc_b.2 w]
      unfold isProjDir at hw_proj
      cases hfn : firstNonzero w with
      | none => rw [hfn] at hw_proj; simp at hw_proj
      | some j => simp
    · apply Fin.ext
      rw [vecDot_scale_left, hw_dot]; simp
  have hbwd_mem : ∀ v ∈ allNonzeroOrtho, bwd v ∈ pairs := by
    intro v hv
    simp only [allNonzeroOrtho, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨_, hnz, hdot⟩ := hv
    unfold bwd
    cases hfn : firstNonzero v with
    | none => exact absurd hfn hnz
    | some j =>
      have hj_spec := firstNonzeroFrom_some_spec v 0 j hfn
      have hvj0 : (v j).val > 0 := by omega
      have hvjp : (v j).val < p := (v j).isLt
      have hinv := modInv_spec hp hvj0 hvjp
      have hinv0 : modInv p (v j).val > 0 := by
        by_cases hz : modInv p (v j).val = 0
        · exfalso; rw [hz, Nat.mul_zero, Nat.zero_mod] at hinv; exact absurd hinv.2 (by omega)
        · omega
      simp only [pairs, List.mem_flatMap, List.mem_map]
      refine ⟨(v j).val, (hmem_sc _).mpr ⟨by omega, hvjp⟩, vecScale hp.pos (modInv p (v j).val) v, ?_, rfl⟩
      simp only [projOrtho, projDirs, List.mem_filter, decide_eq_true_eq]
      refine ⟨⟨mem_allVecs _, ?_⟩, ?_⟩
      · unfold isProjDir
        rw [firstNonzero_vecScale hp (modInv p (v j).val) hinv0 hinv.1 v, hfn]
        simp only [vecScale, decide_eq_true_eq, Nat.mul_comm (modInv p _) _, hinv.2]
      · apply Fin.ext
        rw [vecDot_scale_left, hdot]; simp
  have hright : ∀ v ∈ allNonzeroOrtho, fwd (bwd v) = v := by
    intro v hv
    simp only [allNonzeroOrtho, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨_, hnz, _⟩ := hv
    unfold bwd fwd
    cases hfn : firstNonzero v with
    | none => exact absurd hfn hnz
    | some j =>
      have hj_spec := firstNonzeroFrom_some_spec v 0 j hfn
      have hinv := modInv_spec hp (by omega) (v j).isLt
      dsimp only
      rw [hvecScale_mul, hinv.2, hvecScale_one]
  -- Bijection implies `pairs.length = allNonzeroOrtho.length`!
  have hnod_map : (pairs.map fwd).Nodup := by
    apply nodup_map_inj_on hpairs_nodup
    intro a1 ha1 a2 ha2 heq
    have := congrArg bwd heq; rw [hleft a1 ha1, hleft a2 ha2] at this; exact this
  have hnod_all : allNonzeroOrtho.Nodup := nodup_filter_aux _ (nodup_allVecs p ℓ)
  have hmem_iff : ∀ v, v ∈ pairs.map fwd ↔ v ∈ allNonzeroOrtho := by
    intro v; constructor
    · intro hv; rw [List.mem_map] at hv; obtain ⟨cw, hcw, rfl⟩ := hv; exact hfwd_mem cw hcw
    · intro hv; rw [List.mem_map]; exact ⟨bwd v, hbwd_mem v hv, hright v hv⟩
  have hlen_eq : (p - 1) * projOrtho.length = allNonzeroOrtho.length := by
    have hperm := (List.perm_ext_iff_of_nodup hnod_map hnod_all).mpr hmem_iff
    have hl := List.Perm.length_eq hperm
    rw [List.length_map, hpairs_len] at hl
    exact hl
  rw [← hlen_proj, hlen_eq]
  -- Now evaluate `allNonzeroOrtho.length` = `(allVecs.filter ortho).length - 1` (since `0` is always in `ortho`!)
  let allOrtho := (allVecs p ℓ).filter (fun v => decide (vecDot hp.pos v z = ⟨0, hp.pos⟩))
  have h0_in : vecZero p ℓ hp.pos ∈ allOrtho := by
    simp only [allOrtho, List.mem_filter, decide_eq_true_eq]
    refine ⟨mem_allVecs _, ?_⟩
    apply Fin.ext; simp only [vecDot, vecZero]
    have hz : ∀ n, sumNat n (fun i => if h : i < ℓ then 0 * (z ⟨i, h⟩).val else 0) = 0 := by
      intro n; induction n with
      | zero => rfl
      | succ k ih =>
        change sumNat k _ + (if h : k < ℓ then 0 * (z ⟨k, h⟩).val else 0) = 0
        rw [ih]; by_cases hk : k < ℓ <;> simp [hk]
    rw [hz ℓ, Nat.zero_mod]
  have hall_split : allNonzeroOrtho.length + 1 = allOrtho.length := by
    have h1 := length_filter_add_not_aux allOrtho (fun v => decide (firstNonzero v ≠ none))
    have hf1 : allOrtho.filter (fun v => decide (firstNonzero v ≠ none)) = allNonzeroOrtho := by
      simp only [allOrtho, allNonzeroOrtho, List.filter_filter]
    have hf2 : allOrtho.filter (fun v => !decide (firstNonzero v ≠ none)) = [vecZero p ℓ hp.pos] := by
      have hnod := nodup_filter_aux (fun v => !decide (firstNonzero v ≠ none))
        (nodup_filter_aux (fun v => decide (vecDot hp.pos v z = ⟨0, hp.pos⟩)) (nodup_allVecs p ℓ))
      have hmem : ∀ v, v ∈ allOrtho.filter (fun v => !decide (firstNonzero v ≠ none)) ↔ v ∈ [vecZero p ℓ hp.pos] := by
        intro v
        simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not, List.mem_singleton]
        rw [firstNonzero_none_iff hp.pos]
        constructor
        · rintro ⟨_, hv0⟩; exact hv0
        · intro hv0; subst hv0; exact ⟨h0_in, rfl⟩
      exact List.Perm.eq_singleton ((List.perm_ext_iff_of_nodup hnod (by simp)).mpr hmem)
    rw [hf1, hf2] at h1
    simpa only [List.length_singleton] using h1
  by_cases hz0 : z = vecZero p ℓ hp.pos
  · simp only [hz0, ↓reduceIte]
    have hall_full : allOrtho = allVecs p ℓ := by
      subst hz0
      simp only [allOrtho]
      rw [List.filter_eq_self]
      intro v _; simp only [decide_eq_true_eq]
      apply Fin.ext; simp only [vecDot, vecZero]
      have hz : ∀ n, sumNat n (fun i => if h : i < ℓ then (v ⟨i, h⟩).val * 0 else 0) = 0 := by
        intro n; induction n with
        | zero => rfl
        | succ k ih =>
          change sumNat k _ + (if h : k < ℓ then (v ⟨k, h⟩).val * 0 else 0) = 0
          rw [ih]; by_cases hk : k < ℓ <;> simp [hk]
      rw [hz ℓ, Nat.zero_mod]
    rw [hall_full, length_allVecs] at hall_split
    omega
  · simp only [hz0, ↓reduceIte]
    have hfnz : firstNonzero z ≠ none := fun h => hz0 ((firstNonzero_none_iff hp.pos z).mp h)
    cases hfn : firstNonzero z with
    | none => exact absurd hfn hfnz
    | some j0 =>
      have hj0 := (firstNonzeroFrom_some_spec z 0 j0 hfn).2.1
      have hlen := count_allVecs_ortho_nonzero hp hℓ z j0 hj0
      change allOrtho.length = p ^ (ℓ - 1) at hlen
      omega

/-- Exact count of projective directions in `ℙ^{ℓ-1}(𝔽_p)`: `(p - 1) * |ℙ^{ℓ-1}(𝔽_p)| = p^ℓ - 1`. -/
theorem length_projDirs_mul {p ℓ : Nat} (hp : IsPrime p) (hℓ : ℓ ≥ 1) :
    (p - 1) * (projDirs p ℓ).length = p ^ ℓ - 1 := by
  have h := count_projDirs_ortho hp hℓ (vecZero p ℓ hp.pos)
  simp only [↓reduceIte] at h
  have hall : (projDirs p ℓ).countP (fun w => decide (vecDot hp.pos w (vecZero p ℓ hp.pos) = ⟨0, hp.pos⟩)) =
      (projDirs p ℓ).length := by
    rw [List.countP_eq_length]
    intro w _; simp only [decide_eq_true_eq]
    apply Fin.ext; simp only [vecDot, vecZero]
    have hz : ∀ n, sumNat n (fun i => if h : i < ℓ then (w ⟨i, h⟩).val * 0 else 0) = 0 := by
      intro n; induction n with
      | zero => rfl
      | succ k ih =>
        change sumNat k _ + (if h : k < ℓ then (w ⟨k, h⟩).val * 0 else 0) = 0
        rw [ih]; by_cases hk : k < ℓ <;> simp [hk]
    rw [hz ℓ, Nat.zero_mod]
  rwa [hall] at h

/-- Exact divisibility `(p - 1) ∣ (p^m - 1)` for all `p ≥ 2, m ≥ 0`. -/
theorem sub_one_dvd_pow_sub_one (p m : Nat) (hp : p ≥ 2) :
    (p - 1) * ((p ^ m - 1) / (p - 1)) = p ^ m - 1 := by
  have hdvd : (p - 1) ∣ (p ^ m - 1) := by
    induction m with
    | zero => simp
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hpow : p ^ k ≥ 1 := Nat.pow_pos (by omega)
      refine ⟨q * p + 1, ?_⟩
      have h1 : p ^ (k + 1) - 1 = (p ^ k - 1) * p + (p - 1) := by
        rw [Nat.pow_succ]
        have : (p ^ k - 1) * p + p = p ^ k * p := by
          calc (p ^ k - 1) * p + p = (p ^ k - 1) * p + 1 * p := by rw [Nat.one_mul]
            _ = (p ^ k - 1 + 1) * p := (Nat.add_mul _ _ _).symm
            _ = p ^ k * p := by rw [Nat.sub_add_cancel hpow]
        omega
      rw [h1, hq, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
  exact Nat.mul_div_cancel' hdvd

/-! ## 2. Exact Finite-Field Radon Inversion Identity (`radon_inversion_identity`) -/

/--
**Exact Finite-Field Radon Inversion Identity**:
For every prime `p`, every `ℓ ≥ 1`, every function `tilde_φ : Vec p ℓ → QPhase`, and every `x : Vec p ℓ`:
`∑_{w ∈ ℙ^{ℓ-1}(𝔽_p)} (R_w tilde_φ)(w · x) ≡ p^(ℓ-1) · tilde_φ(x) + ((p^(ℓ-1) - 1)/(p - 1)) · ∑_y tilde_φ(y) (mod 1)`.
-/
theorem radon_inversion_identity {p ℓ : Nat} (hp : IsPrime p) (hℓ : ℓ ≥ 1)
    (tilde_φ : Vec p ℓ → QPhase) (x : Vec p ℓ) :
    QPhase.EqMod1
      (QPhase.sumList (projDirs p ℓ) (fun w => radonTransform hp.pos w tilde_φ (fun _ => vecDot hp.pos w x)))
      (QPhase.nsmul (p ^ (ℓ - 1)) (tilde_φ x) +
       QPhase.nsmul ((p ^ (ℓ - 1) - 1) / (p - 1)) (QPhase.sumList (allVecs p ℓ) tilde_φ)) := by
  unfold radonTransform
  -- Swap sum over `w ∈ projDirs p ℓ` and `y ∈ allVecs p ℓ`!
  have hswap := QPhase.eqMod1_sumList_comm (projDirs p ℓ) (allVecs p ℓ)
    (fun w y => if vecDot hp.pos w y = vecDot hp.pos w x then tilde_φ y else 0)
  refine QPhase.eqMod1_trans hswap ?_
  -- For each y, countP of `w · y = w · x` equals `w · (y - x) = 0`!
  have hdot_eq_iff : ∀ (w y : Vec p ℓ),
      (vecDot hp.pos w y = vecDot hp.pos w x) ↔ (vecDot hp.pos w (vecSub hp.pos y x) = ⟨0, hp.pos⟩) := by
    intro w y
    have hadd : vecAdd hp.pos x (vecSub hp.pos y x) = y := by
      funext i; apply Fin.ext; simp only [vecAdd, vecSub]
      have hx := (x i).isLt; have hy := (y i).isLt
      rw [Nat.add_mod_mod]
      have hrew : (x i).val + ((y i).val + p - (x i).val) = (y i).val + p := by omega
      rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
    have hdot_sum : (vecDot hp.pos w y).val = ((vecDot hp.pos w x).val + (vecDot hp.pos w (vecSub hp.pos y x)).val) % p := by
      have h1 := vecDot_add_right hp.pos w x (vecSub hp.pos y x)
      rwa [hadd] at h1
    constructor
    · intro heq; apply Fin.ext
      have h1 := congrArg Fin.val heq
      rw [hdot_sum] at h1
      apply mod_add_cancel (S := (vecDot hp.pos w x).val) hp.pos (vecDot hp.pos w (vecSub hp.pos y x)).isLt hp.pos
      rw [h1, Nat.add_zero, Nat.mod_eq_of_lt (vecDot hp.pos w x).isLt]
    · intro h0; apply Fin.ext
      rw [hdot_sum, h0, Nat.add_zero, Nat.mod_eq_of_lt (vecDot hp.pos w x).isLt]
  -- Evaluate the inner sum for each y ∈ allVecs p ℓ!
  let c_ortho := (p ^ (ℓ - 1) - 1) / (p - 1)
  have hdiff_cnt : (p ^ ℓ - 1) / (p - 1) = p ^ (ℓ - 1) + c_ortho := by
    have hp2 := hp.1
    have h1 := sub_one_dvd_pow_sub_one p ℓ hp2
    have h2 := sub_one_dvd_pow_sub_one p (ℓ - 1) hp2
    have hpow : p ^ ℓ = p ^ (ℓ - 1) * p := by
      have hℓ1 : (ℓ - 1) + 1 = ℓ := by omega
      calc p ^ ℓ = p ^ ((ℓ - 1) + 1) := by rw [hℓ1]
        _ = p ^ (ℓ - 1) * p := Nat.pow_succ p (ℓ - 1)
    have hmul_eq : (p - 1) * ((p ^ ℓ - 1) / (p - 1)) = (p - 1) * (p ^ (ℓ - 1) + c_ortho) := by
      rw [h1, Nat.mul_add, h2, hpow]
      have hpos : p ^ (ℓ - 1) ≥ 1 := Nat.pow_pos hp.pos
      have hsub : (p - 1) * p ^ (ℓ - 1) + p ^ (ℓ - 1) = p ^ (ℓ - 1) * p := by
        calc (p - 1) * p ^ (ℓ - 1) + p ^ (ℓ - 1) = (p - 1) * p ^ (ℓ - 1) + 1 * p ^ (ℓ - 1) := by rw [Nat.one_mul]
          _ = (p - 1 + 1) * p ^ (ℓ - 1) := (Nat.add_mul _ _ _).symm
          _ = p * p ^ (ℓ - 1) := by rw [Nat.sub_add_cancel (by omega)]
          _ = p ^ (ℓ - 1) * p := Nat.mul_comm _ _
      omega
    exact Nat.eq_of_mul_eq_mul_left (by omega : p - 1 > 0) hmul_eq
  have hinner : ∀ y ∈ allVecs p ℓ,
      QPhase.EqMod1
        (QPhase.sumList (projDirs p ℓ) (fun w => if vecDot hp.pos w y = vecDot hp.pos w x then tilde_φ y else 0))
        ((if multiDeg (vecSub hp.pos y x) = 0 then QPhase.nsmul (p ^ (ℓ - 1)) (tilde_φ y) else 0) +
         QPhase.nsmul c_ortho (tilde_φ y)) := by
    intro y _
    have hite := QPhase.eqMod1_sumList_ite_const (projDirs p ℓ)
      (fun w => decide (vecDot hp.pos w (vecSub hp.pos y x) = ⟨0, hp.pos⟩)) (tilde_φ y)
    have hcongr : QPhase.EqMod1
        (QPhase.sumList (projDirs p ℓ) (fun w => if vecDot hp.pos w y = vecDot hp.pos w x then tilde_φ y else 0))
        (QPhase.sumList (projDirs p ℓ) (fun w => if decide (vecDot hp.pos w (vecSub hp.pos y x) = ⟨0, hp.pos⟩) = true then tilde_φ y else 0)) := by
      apply QPhase.eqMod1_sumList_congr
      intro w _
      by_cases hdy : vecDot hp.pos w y = vecDot hp.pos w x
      · have h0 := (hdot_eq_iff w y).mp hdy; simp [hdy, h0, QPhase.eqMod1_refl]
      · have h0 : vecDot hp.pos w (vecSub hp.pos y x) ≠ ⟨0, hp.pos⟩ := fun h => hdy ((hdot_eq_iff w y).mpr h)
        simp [hdy, h0, QPhase.eqMod1_refl]
    refine QPhase.eqMod1_trans (QPhase.eqMod1_trans hcongr hite) ?_
    have hcnt := count_projDirs_ortho hp hℓ (vecSub hp.pos y x)
    have hsub0_iff : multiDeg (vecSub hp.pos y x) = 0 ↔ vecSub hp.pos y x = vecZero p ℓ hp.pos := by
      constructor
      · intro hd; funext i; apply Fin.ext
        have hle_i : ∀ m, i.val < m → (vecSub hp.pos y x i).val ≤ sumNat m (fun k => if h : k < ℓ then (vecSub hp.pos y x ⟨k, h⟩).val else 0) := by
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
        change (vecSub hp.pos y x i).val ≤ multiDeg (vecSub hp.pos y x) at this
        simp [vecZero]; omega
      · intro h0; rw [h0]; unfold multiDeg
        have h1 : ∀ m, sumNat m (fun i => if h : i < ℓ then (vecZero p ℓ hp.pos ⟨i, h⟩).val else 0) = 0 := by
          intro m; induction m with
          | zero => rfl
          | succ k ih =>
            change sumNat k _ + (if h : k < ℓ then (vecZero p ℓ hp.pos ⟨k, h⟩).val else 0) = 0
            rw [ih]; simp [vecZero]
        exact h1 ℓ
    by_cases hd0 : multiDeg (vecSub hp.pos y x) = 0
    · have h0 := hsub0_iff.mp hd0
      simp only [h0, ↓reduceIte] at hcnt
      have hcnt_val : (projDirs p ℓ).countP (fun w => decide (vecDot hp.pos w (vecZero p ℓ hp.pos) = ⟨0, hp.pos⟩)) =
          p ^ (ℓ - 1) + c_ortho := by
        have h1 := sub_one_dvd_pow_sub_one p ℓ hp.1
        have heq : (p - 1) * ((projDirs p ℓ).countP (fun w => decide (vecDot hp.pos w (vecZero p ℓ hp.pos) = ⟨0, hp.pos⟩))) =
                   (p - 1) * ((p ^ ℓ - 1) / (p - 1)) := by rw [hcnt, h1]
        have := Nat.eq_of_mul_eq_mul_left (by have := hp.1; omega : p - 1 > 0) heq
        rw [this, hdiff_cnt]
      simp only [hd0, ↓reduceIte]
      rw [h0, hcnt_val]
      simp only [QPhase.nsmul, Int.natCast_add]
      exact QPhase.eqMod1_add_zsmul _ _ _
    · have hne : vecSub hp.pos y x ≠ vecZero p ℓ hp.pos := fun h => hd0 (hsub0_iff.mpr h)
      simp only [hne, ↓reduceIte] at hcnt
      have hcnt_val : (projDirs p ℓ).countP (fun w => decide (vecDot hp.pos w (vecSub hp.pos y x) = ⟨0, hp.pos⟩)) =
          c_ortho := by
        have h1 := sub_one_dvd_pow_sub_one p (ℓ - 1) hp.1
        have heq : (p - 1) * ((projDirs p ℓ).countP (fun w => decide (vecDot hp.pos w (vecSub hp.pos y x) = ⟨0, hp.pos⟩))) =
                   (p - 1) * c_ortho := by rw [hcnt, h1]
        exact Nat.eq_of_mul_eq_mul_left (by have := hp.1; omega : p - 1 > 0) heq
      rw [hcnt_val]
      simp only [hd0, ↓reduceIte]
      exact QPhase.eqMod1_symm (QPhase.eqMod1_zero_add _)
  refine QPhase.eqMod1_trans (QPhase.eqMod1_sumList_congr hinner) ?_
  refine QPhase.eqMod1_trans (QPhase.eqMod1_sumList_add (allVecs p ℓ) _ _) ?_
  apply QPhase.eqMod1_add_congr
  · -- Unique y ∈ allVecs p ℓ with multiDeg (y - x) = 0 is y = x!
    have hyx_iff : ∀ y : Vec p ℓ, multiDeg (vecSub hp.pos y x) = 0 ↔ y = x := by
      intro y; constructor
      · intro hd; funext i; apply Fin.ext
        have hle_i : ∀ m, i.val < m → (vecSub hp.pos y x i).val ≤ sumNat m (fun k => if h : k < ℓ then (vecSub hp.pos y x ⟨k, h⟩).val else 0) := by
          intro m; induction m with
          | zero => intro hi; omega
          | succ k ih =>
            intro hi; simp only [sumNat]
            by_cases hik : i.val = k
            · have hkℓ : k < ℓ := by omega
              have hfin : (⟨k, hkℓ⟩ : Fin ℓ) = i := Fin.ext hik.symm
              simp only [hkℓ, ↓reduceDIte, hfin]; omega
            · have := ih (by omega); omega
        have h0 : (vecSub hp.pos y x i).val = 0 := by
          have := hle_i ℓ i.isLt; change (vecSub hp.pos y x i).val ≤ multiDeg (vecSub hp.pos y x) at this; omega
        simp only [vecSub] at h0
        have hy := (y i).isLt; have hx := (x i).isLt
        by_cases hge : (y i).val ≥ (x i).val
        · have hrew : (y i).val + p - (x i).val = ((y i).val - (x i).val) + p := by omega
          rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
      · intro heq; subst heq; unfold multiDeg
        have h1 : ∀ m, sumNat m (fun i => if h : i < ℓ then (vecSub hp.pos y y ⟨i, h⟩).val else 0) = 0 := by
          intro m; induction m with
          | zero => rfl
          | succ k ih =>
            change sumNat k _ + (if h : k < ℓ then (vecSub hp.pos y y ⟨k, h⟩).val else 0) = 0
            rw [ih]
            by_cases hk : k < ℓ
            · simp only [hk, ↓reduceDIte, vecSub]
              have hrew : (y ⟨k, hk⟩).val + p - (y ⟨k, hk⟩).val = p := by omega
              rw [hrew, Nat.mod_self, Nat.add_zero]
            · simp [hk]
        exact h1 ℓ
    have hcongr_x : QPhase.EqMod1
        (QPhase.sumList (allVecs p ℓ) (fun y => if multiDeg (vecSub hp.pos y x) = 0 then QPhase.nsmul (p ^ (ℓ - 1)) (tilde_φ y) else 0))
        (QPhase.sumList (allVecs p ℓ) (fun y => if decide (multiDeg (vecSub hp.pos y x) = 0) = true then QPhase.nsmul (p ^ (ℓ - 1)) (tilde_φ x) else 0)) := by
      apply QPhase.eqMod1_sumList_congr
      intro y _
      by_cases hd0 : multiDeg (vecSub hp.pos y x) = 0
      · have hyx := (hyx_iff y).mp hd0; subst hyx; simp [hd0, QPhase.eqMod1_refl]
      · simp [hd0, QPhase.eqMod1_refl]
    refine QPhase.eqMod1_trans hcongr_x ?_
    have hite := QPhase.eqMod1_sumList_ite_const (allVecs p ℓ)
      (fun y => decide (multiDeg (vecSub hp.pos y x) = 0)) (QPhase.nsmul (p ^ (ℓ - 1)) (tilde_φ x))
    have hcnt1 : (allVecs p ℓ).countP (fun y => decide (multiDeg (vecSub hp.pos y x) = 0)) = 1 := by
      have haux : ∀ (xs : List (Vec p ℓ)), xs.Nodup → x ∈ xs →
          xs.countP (fun y => decide (multiDeg (vecSub hp.pos y x) = 0)) = 1 := by
        intro xs; induction xs with
        | nil => intro _ hm; simp at hm
        | cons hd tl ihtl =>
          intro hnd hm
          have hnot : hd ∉ tl := (List.nodup_cons.mp hnd).1
          have htlnd : tl.Nodup := (List.nodup_cons.mp hnd).2
          simp only [List.countP_cons]
          by_cases hd0 : multiDeg (vecSub hp.pos hd x) = 0
          · have hheq := (hyx_iff hd).mp hd0; subst hheq
            simp only [hd0, decide_true]
            have h0 : tl.countP (fun y => decide (multiDeg (vecSub hp.pos y hd) = 0)) = 0 := by
              rw [List.countP_eq_zero]; intro y hy
              have hne : multiDeg (vecSub hp.pos y hd) ≠ 0 := fun h => hnot (((hyx_iff y).mp h) ▸ hy)
              simp [hne]
            rw [h0]; simp
          · simp only [decide_eq_false hd0, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            rcases List.mem_cons.mp hm with rfl | hmt
            · exact absurd ((hyx_iff x).mpr rfl) hd0
            · exact ihtl htlnd hmt
      exact haux (allVecs p ℓ) (nodup_allVecs p ℓ) (mem_allVecs x)
    rw [hcnt1] at hite
    exact QPhase.eqMod1_trans hite (QPhase.eqMod1_one_zsmul _)
  · exact QPhase.eqMod1_sumList_zsmul (allVecs p ℓ) (c_ortho : Int) tilde_φ

/-! ## 3. Theorem 2a: Complete Resolution of Conjecture B.5 Eq. (119) (`conjecture_B5_eq119`) -/

/-- Decidable check whether `w : Vec p ℓ` is a standard basis vector `e_j`. -/
def isStdBasis {p ℓ : Nat} (hp : p > 0) (w : Vec p ℓ) : Bool :=
  (List.finRange ℓ).any (fun j => decide (multiDeg (vecSub hp w (vecBasis hp j)) = 0))

theorem isStdBasis_iff {p ℓ : Nat} (hp : p > 0) (w : Vec p ℓ) :
    isStdBasis hp w = true ↔ ∃ j : Fin ℓ, w = vecBasis hp j := by
  have hsub0 : ∀ a b : Vec p ℓ, multiDeg (vecSub hp a b) = 0 ↔ a = b := by
    intro a b; constructor
    · intro hd; funext i; apply Fin.ext
      have hle_i : ∀ m, i.val < m → (vecSub hp a b i).val ≤ sumNat m (fun k => if h : k < ℓ then (vecSub hp a b ⟨k, h⟩).val else 0) := by
        intro m; induction m with
        | zero => intro hi; omega
        | succ k ih =>
          intro hi; simp only [sumNat]
          by_cases hik : i.val = k
          · have hkℓ : k < ℓ := by omega
            have hfin : (⟨k, hkℓ⟩ : Fin ℓ) = i := Fin.ext hik.symm
            simp only [hkℓ, ↓reduceDIte, hfin]; omega
          · have := ih (by omega); omega
      have h0 : (vecSub hp a b i).val = 0 := by
        have := hle_i ℓ i.isLt; change (vecSub hp a b i).val ≤ multiDeg (vecSub hp a b) at this; omega
      simp only [vecSub] at h0
      have ha := (a i).isLt; have hb := (b i).isLt
      by_cases hge : (a i).val ≥ (b i).val
      · have hrew : (a i).val + p - (b i).val = ((a i).val - (b i).val) + p := by omega
        rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
    · intro heq; subst heq; unfold multiDeg
      have h1 : ∀ m, sumNat m (fun i => if h : i < ℓ then (vecSub hp a a ⟨i, h⟩).val else 0) = 0 := by
        intro m; induction m with
        | zero => rfl
        | succ k ih =>
          change sumNat k _ + (if h : k < ℓ then (vecSub hp a a ⟨k, h⟩).val else 0) = 0
          rw [ih]; by_cases hk : k < ℓ
          · simp only [hk, ↓reduceDIte, vecSub]
            have : (a ⟨k, hk⟩).val + p - (a ⟨k, hk⟩).val = p := by omega
            rw [this, Nat.mod_self, Nat.add_zero]
          · simp [hk]
      exact h1 ℓ
  unfold isStdBasis
  rw [List.any_eq_true]
  constructor
  · rintro ⟨j, _, hj⟩
    simp only [decide_eq_true_eq] at hj
    exact ⟨j, (hsub0 w (vecBasis hp j)).mp hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, List.mem_finRange j, by simp only [decide_eq_true_eq]; exact (hsub0 w (vecBasis hp j)).mpr hj⟩

/-- Non-basis projective directions (the exact `r = (p^ℓ - 1)/(p - 1) - ℓ` ancilla rows `N`). -/
def ancillaDirs (p ℓ : Nat) (hp : p > 0) : List (Vec p ℓ) :=
  (projDirs p ℓ).filter (fun w => !isStdBasis hp w)

theorem vecBasis_isProjDir {p ℓ : Nat} (hp : IsPrime p) (j : Fin ℓ) :
    isProjDir (vecBasis hp.pos j) = true := by
  have hp2 := hp.1
  have h1p : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  have hfn : firstNonzero (vecBasis hp.pos j) = some j := by
    suffices hgo : ∀ d k, j.val - k = d → k ≤ j.val →
        firstNonzeroFrom (vecBasis hp.pos j) k = some j by
      exact hgo j.val 0 (Nat.sub_zero j.val) (Nat.zero_le j.val)
    intro d; induction d with
    | zero =>
      intro k hd hkj
      have hkeq : k = j.val := by omega
      subst hkeq
      rw [firstNonzeroFrom]
      simp only [j.isLt, ↓reduceDIte]
      have hfin : (⟨j.val, j.isLt⟩ : Fin ℓ) = j := rfl
      simp only [hfin, vecBasis, ↓reduceIte, h1p, ne_eq, Nat.one_ne_zero, not_false_eq_true]
    | succ m ih =>
      intro k hd hkj
      have hkℓ : k < ℓ := by have := j.isLt; omega
      rw [firstNonzeroFrom]
      simp only [hkℓ, ↓reduceDIte]
      have hne : (⟨k, hkℓ⟩ : Fin ℓ) ≠ j := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp only [vecBasis, hne, ↓reduceIte, ne_eq, not_true_eq_false]
      exact ih (k + 1) (by omega) (by omega)
  unfold isProjDir
  rw [hfn]
  simp only [vecBasis, ↓reduceIte, h1p, decide_true]

theorem length_ancillaDirs {p ℓ : Nat} (hp : IsPrime p) (hℓ : ℓ ≥ 1) :
    (ancillaDirs p ℓ hp.pos).length + ℓ = (p ^ ℓ - 1) / (p - 1) := by
  have hsplit := length_filter_add_not_aux (projDirs p ℓ) (isStdBasis hp.pos)
  -- Show `(projDirs p ℓ).filter (isStdBasis hp.pos)` is a Perm of `(List.finRange ℓ).map (vecBasis hp.pos)`!
  let stdList := (List.finRange ℓ).map (vecBasis hp.pos)
  have hstd_nodup : stdList.Nodup := by
    apply nodup_map_inj_on (List.nodup_finRange ℓ)
    intro j1 _ j2 _ heq
    have h1 := congrArg Fin.val (congrFun heq j1)
    simp only [vecBasis, ↓reduceIte] at h1
    by_cases h12 : j1 = j2
    · exact h12
    · simp only [h12, ↓reduceIte] at h1
      have hp2 := hp.1
      rw [Nat.mod_eq_of_lt (show 1 < p by omega)] at h1; omega
  have hfilt_nodup : ((projDirs p ℓ).filter (isStdBasis hp.pos)).Nodup :=
    nodup_filter_aux _ (nodup_projDirs p ℓ)
  have hmem_iff : ∀ w, w ∈ (projDirs p ℓ).filter (isStdBasis hp.pos) ↔ w ∈ stdList := by
    intro w; simp only [List.mem_filter, projDirs, stdList, List.mem_map, List.mem_finRange, true_and]
    rw [isStdBasis_iff]
    constructor
    · rintro ⟨_, j, rfl⟩; exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨⟨mem_allVecs _, vecBasis_isProjDir hp j⟩, j, rfl⟩
  have hperm := (List.perm_ext_iff_of_nodup hfilt_nodup hstd_nodup).mpr hmem_iff
  have hlen_std : ((projDirs p ℓ).filter (isStdBasis hp.pos)).length = ℓ := by
    rw [List.Perm.length_eq hperm]; simp [stdList]
  have hlen_proj : (projDirs p ℓ).length = (p ^ ℓ - 1) / (p - 1) := by
    have h1 := length_projDirs_mul hp hℓ
    have h2 := sub_one_dvd_pow_sub_one p ℓ hp.1
    exact Nat.eq_of_mul_eq_mul_left (by have := hp.1; omega : p - 1 > 0) (by rw [h1, h2])
  change ((projDirs p ℓ).filter (isStdBasis hp.pos)).length + (ancillaDirs p ℓ hp.pos).length = (projDirs p ℓ).length at hsplit
  rw [hlen_std, hlen_proj] at hsplit
  omega

/--
**Theorem 2a (`conjecture_B5_eq119`) — Complete Universal Proof of Conjecture B.5 Eq. (119)**:
For **every prime `p`**, **every `ℓ ≥ 1`**, **every level `L ≥ 0`**, and **every `D[φ] ∈ 𝒞_d^{(L), ℓ}`**,
with `r = (p^ℓ - 1)/(p - 1) - ℓ` ancillas and **zero affine shifts (`d = 0`)**:
there exist an explicit matrix `N : Fin r → Vec p ℓ` (the non-basis projective directions),
`ℓ` single-qudit functions `f_std : Fin ℓ → Vec p 1 → QPhase` in `𝒞_d^{(L), 1}`, and
`r` single-qudit functions `f_anc : Fin r → Vec p 1 → QPhase` in `𝒞_d^{(L), 1}` such that
for **every `x ∈ ℤ_p^ℓ`**:
`φ(x) ≡ ∑_{i < ℓ} f_std i (x_i) + ∑_{b < r} f_anc b (N b · x) (mod 1)`.
-/
theorem conjecture_B5_eq119 {p ℓ L : Nat} (hp : IsPrime p) (hℓ : ℓ ≥ 1)
    {φ : Vec p ℓ → QPhase} (hφ : InDiagClifford p ℓ hp.pos L φ) :
    let r := (p ^ ℓ - 1) / (p - 1) - ℓ
    ∃ (N : Fin r → Vec p ℓ)
      (f_std : Fin ℓ → Vec p 1 → QPhase)
      (f_anc : Fin r → Vec p 1 → QPhase),
      (∀ i : Fin ℓ, InDiagClifford p 1 hp.pos L (f_std i)) ∧
      (∀ b : Fin r, InDiagClifford p 1 hp.pos L (f_anc b)) ∧
      ∀ x : Vec p ℓ, QPhase.EqMod1 (φ x)
        (QPhase.sumList (List.finRange ℓ) (fun i => f_std i (fun _ => x i)) +
         QPhase.sumList (List.finRange r) (fun b => f_anc b (fun _ => vecDot hp.pos (N b) x))) := by
  dsimp only
  -- Step 1: Lift φ to tilde_φ ∈ 𝒞_d^{(L + (p-1)(ℓ-1)), ℓ} with p^(ℓ-1) · tilde_φ ≡ φ - φ 0!
  obtain ⟨tilde_φ, htilde_lvl, htilde_mul⟩ := cgk_lift_exists hp hℓ hφ
  -- Step 2: Set r and extract N from ancillaDirs!
  let r := (p ^ ℓ - 1) / (p - 1) - ℓ
  have hanc_len : (ancillaDirs p ℓ hp.pos).length = r := by
    have h := length_ancillaDirs hp hℓ; dsimp only [r]; omega
  let N : Fin r → Vec p ℓ := fun b => (ancillaDirs p ℓ hp.pos)[b.val]'(by omega)
  -- Step 3: Define constant correction c_corr = φ 0 - c_ortho * ∑_y tilde_φ y, absorbed into f_std 0!
  let c_ortho := (p ^ (ℓ - 1) - 1) / (p - 1)
  let c_corr : QPhase := φ (vecZero p ℓ hp.pos) - QPhase.nsmul c_ortho (QPhase.sumList (allVecs p ℓ) tilde_φ)
  let f_std : Fin ℓ → Vec p 1 → QPhase := fun i u =>
    if i.val = 0 then radonTransform hp.pos (vecBasis hp.pos i) tilde_φ u + c_corr
    else radonTransform hp.pos (vecBasis hp.pos i) tilde_φ u
  let f_anc : Fin r → Vec p 1 → QPhase := fun b u =>
    radonTransform hp.pos (N b) tilde_φ u
  -- Helper: every w ∈ projDirs has Radon transform in 𝒞_d^{(L), 1}!
  have hrad_lvl : ∀ w, isProjDir w = true → InDiagClifford p 1 hp.pos L (radonTransform hp.pos w tilde_φ) := by
    intro w hw
    obtain ⟨j0, _, hj0⟩ := projDir_has_pivot hw
    have hdrop := hyperplane_radon_level_drop hp hℓ (by omega) w j0 hj0 htilde_lvl
    rwa [Nat.add_sub_cancel] at hdrop
  refine ⟨N, f_std, f_anc, ?_, ?_, ?_⟩
  · -- f_std i ∈ 𝒞_d^{(L), 1}
    intro i
    have hr := hrad_lvl (vecBasis hp.pos i) (vecBasis_isProjDir hp i)
    by_cases hi0 : i.val = 0
    · refine inDiagClifford_congr (f := fun u => radonTransform hp.pos (vecBasis hp.pos i) tilde_φ u + c_corr)
        (fun u => by simp [f_std, hi0, QPhase.eqMod1_refl]) ?_
      exact inDiagClifford_add hr (inDiagClifford_const hp.pos c_corr)
    · refine inDiagClifford_congr (f := radonTransform hp.pos (vecBasis hp.pos i) tilde_φ)
        (fun u => by simp [f_std, hi0, QPhase.eqMod1_refl]) hr
  · -- f_anc b ∈ 𝒞_d^{(L), 1}
    intro b
    have hblt : b.val < (ancillaDirs p ℓ hp.pos).length := by rw [hanc_len]; exact b.isLt
    have hmem : N b ∈ projDirs p ℓ := (List.mem_filter.mp (List.getElem_mem hblt)).1
    exact hrad_lvl (N b) (List.mem_filter.mp hmem).2
  · -- Pointwise exact reconstruction for EVERY x ∈ Vec p ℓ!
    intro x
    -- 1. Split sumList (projDirs p ℓ) into stdDirs ++ ancillaDirs!
    let stdList := (List.finRange ℓ).map (vecBasis hp.pos)
    have hperm : List.Perm (projDirs p ℓ) (stdList ++ ancillaDirs p ℓ hp.pos) := by
      have hstd_nd : stdList.Nodup := by
        apply nodup_map_inj_on (List.nodup_finRange ℓ)
        intro j1 _ j2 _ heq
        have h1 := congrArg Fin.val (congrFun heq j1)
        simp only [vecBasis, ↓reduceIte] at h1
        by_cases h12 : j1 = j2
        · exact h12
        · simp only [h12, ↓reduceIte] at h1
          rw [Nat.mod_eq_of_lt (show 1 < p by have := hp.1; omega)] at h1; omega
      have hanc_nd : (ancillaDirs p ℓ hp.pos).Nodup := nodup_filter_aux _ (nodup_projDirs p ℓ)
      have happ_nd : (stdList ++ ancillaDirs p ℓ hp.pos).Nodup := by
        rw [List.nodup_append]
        refine ⟨hstd_nd, hanc_nd, fun a ha b hb hab => ?_⟩
        subst hab
        rw [List.mem_map] at ha; obtain ⟨j, _, rfl⟩ := ha
        have hnot := (List.mem_filter.mp hb).2
        simp only [Bool.not_eq_true'] at hnot
        have htrue : isStdBasis hp.pos (vecBasis hp.pos j) = true := (isStdBasis_iff hp.pos _).mpr ⟨j, rfl⟩
        rw [htrue] at hnot; cases hnot
      apply (List.perm_ext_iff_of_nodup (nodup_projDirs p ℓ) happ_nd).mpr
      intro w; rw [List.mem_append]
      constructor
      · intro hw
        by_cases hs : isStdBasis hp.pos w = true
        · left
          obtain ⟨j, rfl⟩ := (isStdBasis_iff hp.pos w).mp hs
          rw [List.mem_map]; exact ⟨j, List.mem_finRange j, rfl⟩
        · right
          simp only [ancillaDirs, List.mem_filter, Bool.not_eq_true']
          exact ⟨hw, Bool.eq_false_iff.mpr hs⟩
      · rintro (hs | ha)
        · rw [List.mem_map] at hs; obtain ⟨j, _, rfl⟩ := hs
          simp only [projDirs, List.mem_filter]
          exact ⟨mem_allVecs _, vecBasis_isProjDir hp j⟩
        · exact (List.mem_filter.mp ha).1
    -- Sum over projDirs = sum over stdList + sum over ancillaDirs!
    let G : Vec p ℓ → QPhase := fun w => radonTransform hp.pos w tilde_φ (fun _ => vecDot hp.pos w x)
    have hsplit_sum : QPhase.EqMod1 (QPhase.sumList (projDirs p ℓ) G)
        (QPhase.sumList (List.finRange ℓ) (fun i => radonTransform hp.pos (vecBasis hp.pos i) tilde_φ (fun _ => x i)) +
         QPhase.sumList (List.finRange r) (fun b => f_anc b (fun _ => vecDot hp.pos (N b) x))) := by
      refine QPhase.eqMod1_trans (eqMod1_sumList_perm hperm G) ?_
      refine QPhase.eqMod1_trans (QPhase.eqMod1_sumList_append stdList (ancillaDirs p ℓ hp.pos) G) ?_
      apply QPhase.eqMod1_add_congr
      · -- stdList map: vecDot (vecBasis i) x = x i!
        rw [QPhase.eqMod1_sumList_map]
        apply QPhase.eqMod1_sumList_congr
        intro i _
        have hdot_basis : vecDot hp.pos (vecBasis hp.pos i) x = x i := by
          apply Fin.ext; simp only [vecDot]
          have h1 : ∀ n, sumNat n (fun k => if h : k < ℓ then (vecBasis hp.pos i ⟨k, h⟩).val * (x ⟨k, h⟩).val else 0) =
              if i.val < n then (1 % p) * (x i).val else 0 := by
            intro n; induction n with
            | zero => simp [sumNat]
            | succ k ihk =>
              simp only [sumNat, ihk]
              by_cases hkℓ : k < ℓ
              · simp only [hkℓ, ↓reduceDIte]
                by_cases hki : k = i.val
                · have hfin : (⟨k, hkℓ⟩ : Fin ℓ) = i := Fin.ext hki
                  simp only [hfin, vecBasis, ↓reduceIte, show ¬(i.val < k) by omega, show i.val < k + 1 by omega, Nat.zero_add]
                · have hne : (⟨k, hkℓ⟩ : Fin ℓ) ≠ i := fun h => hki (congrArg Fin.val h)
                  simp only [vecBasis, hne, ↓reduceIte, Nat.zero_mul, Nat.add_zero, show (i.val < k + 1) ↔ (i.val < k) by omega]
              · simp only [hkℓ, ↓reduceDIte, show i.val < k by omega, show i.val < k + 1 by omega, ↓reduceIte, Nat.add_zero]
          rw [h1 ℓ]
          simp only [i.isLt, ↓reduceIte]
          rw [Nat.mod_eq_of_lt (show 1 < p by have := hp.1; omega), Nat.one_mul, Nat.mod_eq_of_lt (x i).isLt]
        simp only [G, hdot_basis]
        exact QPhase.eqMod1_refl _
      · -- ancillaDirs == (List.finRange r).map N!
        have hlist_eq : ancillaDirs p ℓ hp.pos = (List.finRange r).map N := by
          apply List.ext_getElem
          · simp [hanc_len]
          · intro idx h1 h2
            simp [N]
        rw [hlist_eq, QPhase.eqMod1_sumList_map]
        exact QPhase.eqMod1_refl _
    -- 2. Relate sumList f_std to (sumList radon_std) + c_corr!
    have hstd_corr : QPhase.EqMod1
        (QPhase.sumList (List.finRange ℓ) (fun i => f_std i (fun _ => x i)))
        (QPhase.sumList (List.finRange ℓ) (fun i => radonTransform hp.pos (vecBasis hp.pos i) tilde_φ (fun _ => x i)) + c_corr) := by
      have hterm : ∀ i ∈ List.finRange ℓ,
          QPhase.EqMod1 (f_std i (fun _ => x i))
            (radonTransform hp.pos (vecBasis hp.pos i) tilde_φ (fun _ => x i) + (if i.val = 0 then c_corr else 0)) := by
        intro i _
        by_cases hi0 : i.val = 0
        · simp [f_std, hi0, QPhase.eqMod1_refl]
        · simp only [f_std, hi0, ↓reduceIte]; exact QPhase.eqMod1_symm (QPhase.eqMod1_add_zero _)
      refine QPhase.eqMod1_trans (QPhase.eqMod1_sumList_congr hterm) ?_
      refine QPhase.eqMod1_trans (QPhase.eqMod1_sumList_add (List.finRange ℓ) _ _) ?_
      apply QPhase.eqMod1_add_congr (QPhase.eqMod1_refl _)
      have hite := QPhase.eqMod1_sumList_ite_const (List.finRange ℓ) (fun i => decide (i.val = 0)) c_corr
      have hcongr : QPhase.EqMod1
          (QPhase.sumList (List.finRange ℓ) (fun i => if i.val = 0 then c_corr else 0))
          (QPhase.sumList (List.finRange ℓ) (fun i => if decide (i.val = 0) = true then c_corr else 0)) := by
        apply QPhase.eqMod1_sumList_congr; intro i _; by_cases hi0 : i.val = 0 <;> simp [hi0, QPhase.eqMod1_refl]
      have hcnt1 : (List.finRange ℓ).countP (fun i => decide (i.val = 0)) = 1 := by
        have haux : ∀ (xs : List (Fin ℓ)), xs.Nodup → (⟨0, by omega⟩ : Fin ℓ) ∈ xs →
            xs.countP (fun i => decide (i.val = 0)) = 1 := by
          intro xs; induction xs with
          | nil => intro _ hm; simp at hm
          | cons hd tl ihtl =>
            intro hnd hm
            have hnot : hd ∉ tl := (List.nodup_cons.mp hnd).1
            have htlnd : tl.Nodup := (List.nodup_cons.mp hnd).2
            simp only [List.countP_cons]
            by_cases h0 : hd.val = 0
            · simp only [h0, decide_true]
              have htl0 : tl.countP (fun i => decide (i.val = 0)) = 0 := by
                rw [List.countP_eq_zero]; intro y hy
                have hne : y.val ≠ 0 := fun h => hnot ((Fin.ext (h.trans h0.symm)) ▸ hy)
                simp [hne]
              rw [htl0]; simp
            · simp only [decide_eq_false h0, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              rcases List.mem_cons.mp hm with rfl | hmt
              · exact absurd rfl h0
              · exact ihtl htlnd hmt
        exact haux (List.finRange ℓ) (List.nodup_finRange ℓ) (List.mem_finRange _)
      rw [hcnt1] at hite
      exact QPhase.eqMod1_trans hcongr (QPhase.eqMod1_trans hite (QPhase.eqMod1_one_zsmul _))
    -- 3. Combine Radon inversion + htilde_mul + c_corr!
    have hinv := radon_inversion_identity hp hℓ tilde_φ x
    -- From hinv and htilde_mul:
    -- sumList (projDirs) G ≡ (φ x - φ 0) + c_ortho * sum tilde_φ
    -- Adding c_corr = φ 0 - c_ortho * sum tilde_φ gives φ x!
    have hsum_add : QPhase.EqMod1
        (QPhase.sumList (projDirs p ℓ) G + c_corr) (φ x) := by
      refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr hinv (QPhase.eqMod1_refl c_corr)) ?_
      refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (QPhase.eqMod1_add_congr (htilde_mul x) (QPhase.eqMod1_refl _)) (QPhase.eqMod1_refl _)) ?_
      dsimp only [c_corr]
      apply QPhase.eqMod1_of_eqQ
      generalize φ x = A, φ (vecZero p ℓ hp.pos) = B, QPhase.nsmul c_ortho (QPhase.sumList (allVecs p ℓ) tilde_φ) = C
      change ((((A.num * (B.den : Int) + (-B.num) * (A.den : Int)) * (C.den : Int) +
                C.num * ((A.den * B.den : Nat) : Int)) * ((B.den * C.den : Nat) : Int) +
               (B.num * (C.den : Int) + (-C.num) * (B.den : Int)) * (((A.den * B.den) * C.den : Nat) : Int)) *
               (A.den : Int)) =
             (A.num * ((((A.den * B.den) * C.den) * (B.den * C.den) : Nat) : Int))
      simp only [Int.natCast_mul]; grind
    -- Connect LHS = (sumList f_std) + (sumList f_anc) ≡ (sumList projDirs G) + c_corr ≡ φ x!
    have hreassoc : QPhase.EqMod1
        (QPhase.sumList (List.finRange ℓ) (fun i => f_std i (fun _ => x i)) +
         QPhase.sumList (List.finRange r) (fun b => f_anc b (fun _ => vecDot hp.pos (N b) x)))
        (QPhase.sumList (projDirs p ℓ) G + c_corr) := by
      refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr hstd_corr (QPhase.eqMod1_refl _)) ?_
      -- (S1 + c_corr) + S2 ≡ (S1 + S2) + c_corr ≡ (sumList projDirs G) + c_corr
      refine QPhase.eqMod1_trans ?_ (QPhase.eqMod1_add_congr (QPhase.eqMod1_symm hsplit_sum) (QPhase.eqMod1_refl _))
      refine QPhase.eqMod1_trans (QPhase.eqMod1_add_assoc _ _ _) ?_
      refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (QPhase.eqMod1_refl _) (QPhase.eqMod1_add_comm _ _)) ?_
      exact QPhase.eqMod1_symm (QPhase.eqMod1_add_assoc _ _ _)
    exact QPhase.eqMod1_symm (QPhase.eqMod1_trans hreassoc hsum_add)

/-! ## 4. Theorem 2b: Complete Literal Resolution of Conjecture B.5 Eq. (118) — Abelian On-Site Stabilizer Group -/

/-- Abstract faithful phase ring `(K, χ)` (e.g. `ℂ` with `χ(q) = exp(2πi q)`),
allowing exact statement of Hilbert-space stabilizer uniqueness without axioms or floats. -/
structure PhaseRing (K : Type) where
  zero : K
  one : K
  add : K → K → K
  mul : K → K → K
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  zero_mul : ∀ a, mul zero a = zero
  /-- Character `χ : ℚ / ℤ → K×`, e.g. `q ↦ exp(2πi q)`. -/
  chi : QPhase → K
  chi_zero : chi 0 = one
  chi_add : ∀ a b, chi (a + b) = mul (chi a) (chi b)
  chi_congr : ∀ a b, QPhase.EqMod1 a b → chi a = chi b
  /-- Faithfulness: if `c ≠ 1` and `c * a = a`, then `a = 0` (i.e., `K` is an integral domain on phases). -/
  phase_eig_zero : ∀ q a, ¬ QPhase.EqMod1 q 0 → mul (chi q) a = a → a = zero

/-- Literal on-site `X𝒞_d^{(k)}` stabilizer operator in `𝒢^{(k), n}` (`arXiv:2610.00464v1`, Eq. 103). -/
structure OnSiteStabOp (p n k : Nat) (hp : p > 0) where
  shift : Vec p n
  sitePhases : Fin n → Vec p 1 → QPhase
  level_ok : ∀ i : Fin n, InDiagClifford p 1 hp k (sitePhases i)

/-- Literal action of an on-site operator `g = X(v) D[∑_i f_i(y_i)] ∈ 𝒢^{(k), n}` on a state `ψ : Vec p n → K`:
`(g · ψ)(y) = (∏_i χ(f_i((y - v)_i))) · ψ(y - v)`. -/
def OnSiteStabOp.act {p n k : Nat} {hp : p > 0} {K : Type} (R : PhaseRing K)
    (op : OnSiteStabOp p n k hp) (ψ : Vec p n → K) (y : Vec p n) : K :=
  let y_prev := vecSub hp y op.shift
  let totPhase := QPhase.sumList (List.finRange n) (fun i => op.sitePhases i (fun _ => y_prev i))
  R.mul (R.chi totPhase) (ψ y_prev)

/-- Pack `(x, y_M, y_N) ∈ ℤ_p^ℓ × ℤ_p^{n₁} × ℤ_p^r` into a single `n`-qudit basis index `Vec p (ℓ + n₁ + r)`. -/
def packTriple {p ℓ n1 r : Nat} (x : Vec p ℓ) (yM : Vec p n1) (yN : Vec p r) :
    Vec p (ℓ + n1 + r) :=
  fun i =>
    if h1 : i.val < ℓ then x ⟨i.val, h1⟩
    else if h2 : i.val < ℓ + n1 then yM ⟨i.val - ℓ, by omega⟩
    else yN ⟨i.val - (ℓ + n1), by omega⟩

/-- Extract the first `ℓ` coordinates from `y : Vec p (ℓ + n₁ + r)`. -/
def projFirst {p ℓ n1 r : Nat} (y : Vec p (ℓ + n1 + r)) : Vec p ℓ :=
  fun j => y ⟨j.val, by omega⟩

/-- Extract the middle `n₁` coordinates from `y : Vec p (ℓ + n₁ + r)`. -/
def projMid {p ℓ n1 r : Nat} (y : Vec p (ℓ + n1 + r)) : Vec p n1 :=
  fun a => y ⟨ℓ + a.val, by omega⟩

/-- Extract the last `r` coordinates from `y : Vec p (ℓ + n₁ + r)`. -/
def projLast {p ℓ n1 r : Nat} (y : Vec p (ℓ + n1 + r)) : Vec p r :=
  fun b => y ⟨ℓ + n1 + b.val, by omega⟩

/-- Linear matrix-vector product `(M · x + c)_a = (M_a · x + c_a) mod p`. -/
def matVecAffine {p ℓ m : Nat} (hp : p > 0) (M : Fin m → Vec p ℓ) (c : Vec p m) (x : Vec p ℓ) : Vec p m :=
  fun a => ⟨((vecDot hp (M a) x).val + (c a).val) % p, Nat.mod_lt _ hp⟩

/--
**Theorem 2b (`conjecture_B5_eq118_abelian`) — Complete Literal Proof of Conjecture B.5 Eq. (118)**:
For **every prime `p`**, **every `k ≥ 1`**, **every `ℓ ≥ 1`**, **every `D[φ] ∈ 𝒞_d^{(k + 1), ℓ}`**,
and **every `M ∈ ℤ_p^{n₁ × ℓ}, c ∈ ℤ_p^{n₁}`**, with `r = (p^ℓ - 1)/(p - 1) - ℓ` ancillas, `n = ℓ + n₁ + r`,
and **zero ancilla shifts (`d = 0`)**:
there exist `N : Fin r → Vec p ℓ` and an explicit family of `n` **on-site** level-`k` stabilizer generators
`gens : List (OnSiteStabOp p n k hp.pos)` in `𝒢^{(k), n}` such that over **every** faithful phase ring `(K, χ)`:
1. **Abelian:** All generators pairwise commute on every state `ψ : Vec p n → K`,
2. **Stabilization:** Every generator fixes the exact lifted state
   `ψ_lift(y) = if y_M = M y_1 + c ∧ y_N = N y_1 then χ(φ(y_1)) else 0`,
3. **Uniqueness (`|ψ_lift⟩ ∈ Ψ_{𝒢^{(k), n}}`):** Any state `ψ : Vec p n → K` fixed by all generators in `gens`
   is a global scalar multiple of `ψ_lift` (`∃ λ : K, ∀ y, ψ y = λ · ψ_lift y`)!
-/
theorem conjecture_B5_eq118_abelian {p ℓ n1 k : Nat} (hp : IsPrime p) (hℓ : ℓ ≥ 1) (hk : k ≥ 1)
    {φ : Vec p ℓ → QPhase} (hφ : InDiagClifford p ℓ hp.pos (k + 1) φ)
    (M : Fin n1 → Vec p ℓ) (c : Vec p n1) :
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
        -- (1) Pairwise commuting (Abelian on-site stabilizer group!)
        (∀ g1 ∈ gens, ∀ g2 ∈ gens, ∀ ψ : Vec p n → K, ∀ y : Vec p n,
          g1.act R (g2.act R ψ) y = g2.act R (g1.act R ψ) y) ∧
        -- (2) Stabilizes ψ_lift
        (∀ g ∈ gens, ∀ y : Vec p n, g.act R ψ_lift y = ψ_lift y) ∧
        -- (3) Uniquely stabilizes ψ_lift (1-dimensional stabilized codespace!)
        (∀ ψ : Vec p n → K, (∀ g ∈ gens, ∀ y : Vec p n, g.act R ψ y = ψ y) →
          ∃ lam : K, ∀ y : Vec p n, ψ y = R.mul lam (ψ_lift y)) := by
  dsimp only
  let r := (p ^ ℓ - 1) / (p - 1) - ℓ
  let n := ℓ + n1 + r
  -- Apply Theorem 2a (Eq. 119) at level L = k + 1!
  obtain ⟨N, f_std, f_anc, hf_std_lvl, hf_anc_lvl, hrecon⟩ := conjecture_B5_eq119 hp hℓ hφ
  -- Helper: linear phase u ↦ (coeff * u_0 + const) / p lies in 𝒞_d^{(1), 1} ⊆ 𝒞_d^{(k), 1}!
  have hlin_lvl : ∀ (coeff const : Int),
      InDiagClifford p 1 hp.pos k (fun u => QPhase.mkFrac (coeff * (u ⟨0, by omega⟩).val + const) p hp.pos) := by
    intro coeff const
    apply inDiagClifford_mono_le hk
    intro s u1 u2
    dsimp only [delta, vecAdd, QPhase.mkFrac]
    -- Both differences equal coeff * s_0 / p (mod 1)!
    have hd : ∀ u : Vec p 1, QPhase.EqMod1
        (QPhase.mkFrac (coeff * (((u ⟨0, by omega⟩).val + (s ⟨0, by omega⟩).val) % p) + const) p hp.pos -
         QPhase.mkFrac (coeff * (u ⟨0, by omega⟩).val + const) p hp.pos)
        (QPhase.mkFrac (coeff * (s ⟨0, by omega⟩).val) p hp.pos) := by
      intro u
      have hmod : (((u ⟨0, by omega⟩).val + (s ⟨0, by omega⟩).val) % p : Int) +
          ((u ⟨0, by omega⟩).val + (s ⟨0, by omega⟩).val) / p * (p : Int) =
          (u ⟨0, by omega⟩).val + (s ⟨0, by omega⟩).val := by
        have hdm := Nat.div_add_mod ((u ⟨0, by omega⟩).val + (s ⟨0, by omega⟩).val) p
        have : ((p * (((u ⟨0, by omega⟩).val + (s ⟨0, by omega⟩).val) / p) +
                 ((u ⟨0, by omega⟩).val + (s ⟨0, by omega⟩).val) % p : Nat) : Int) =
               (((u ⟨0, by omega⟩).val + (s ⟨0, by omega⟩).val : Nat) : Int) := congrArg Nat.cast hdm
        simp only [Int.natCast_add, Int.natCast_mul] at this
        grind
      refine ⟨-(coeff * (((u ⟨0, by omega⟩).val + (s ⟨0, by omega⟩).val) / p : Int)), ?_⟩
      change ((coeff * (((u ⟨0, by omega⟩).val + (s ⟨0, by omega⟩).val) % p) + const) * (p : Int) +
              (-(coeff * (u ⟨0, by omega⟩).val + const)) * (p : Int)) * (p : Int) -
             (coeff * (s ⟨0, by omega⟩).val) * ((p * p : Nat) : Int) =
             -(coeff * (((u ⟨0, by omega⟩).val + (s ⟨0, by omega⟩).val) / p : Int)) * (((p * p : Nat) : Int) * (p : Int))
      simp only [Int.natCast_mul]
      grind
    exact QPhase.eqMod1_trans (hd u1) (QPhase.eqMod1_symm (hd u2))
  -- 1. Build the n1 on-site Pauli-Z parity checks P_a (fixing (y_M)_a = (M y_1 + c)_a):
  let genP : Fin n1 → OnSiteStabOp p n k hp.pos := fun a =>
    { shift := vecZero p n hp.pos
      sitePhases := fun i u =>
        if hi1 : i.val < ℓ then
          QPhase.mkFrac (-((M a ⟨i.val, hi1⟩).val : Int) * (u ⟨0, by omega⟩).val + 0) p hp.pos
        else if i.val = ℓ + a.val then
          QPhase.mkFrac (1 * (u ⟨0, by omega⟩).val + (-((c a).val : Int))) p hp.pos
        else 0
      level_ok := fun i => by
        by_cases hi1 : i.val < ℓ
        · simp only [hi1, ↓reduceDIte]; exact hlin_lvl (-((M a ⟨i.val, hi1⟩).val : Int)) 0
        · by_cases hia : i.val = ℓ + a.val
          · simp only [hi1, ↓reduceDIte]; simp only [hia, ↓reduceIte]; exact hlin_lvl 1 (-((c a).val : Int))
          · simp only [hi1, ↓reduceDIte]; simp only [hia, ↓reduceIte]; exact inDiagClifford_zero_fun hp.pos }
  -- 2. Build the r on-site Pauli-Z parity checks Q_b (fixing (y_N)_b = (N y_1)_b):
  let genQ : Fin r → OnSiteStabOp p n k hp.pos := fun b =>
    { shift := vecZero p n hp.pos
      sitePhases := fun i u =>
        if hi1 : i.val < ℓ then
          QPhase.mkFrac (-((N b ⟨i.val, hi1⟩).val : Int) * (u ⟨0, by omega⟩).val + 0) p hp.pos
        else if i.val = ℓ + n1 + b.val then
          QPhase.mkFrac (1 * (u ⟨0, by omega⟩).val + 0) p hp.pos
        else 0
      level_ok := fun i => by
        by_cases hi1 : i.val < ℓ
        · simp only [hi1, ↓reduceDIte]; exact hlin_lvl (-((N b ⟨i.val, hi1⟩).val : Int)) 0
        · by_cases hib : i.val = ℓ + n1 + b.val
          · simp only [hi1, ↓reduceDIte]; simp only [hib, ↓reduceIte]; exact hlin_lvl 1 0
          · simp only [hi1, ↓reduceDIte]; simp only [hib, ↓reduceIte]; exact inDiagClifford_zero_fun hp.pos }
  -- 3. Build the ℓ on-site level-k shift-phase generators g_j = U X(v_j) U†!
  -- On-site potential Φ_i : Vec p 1 → QPhase in 𝒞_d^{(k+1), 1}:
  let sitePhi : Fin n → Vec p 1 → QPhase := fun i u =>
    if h1 : i.val < ℓ then f_std ⟨i.val, h1⟩ u
    else if h2 : i.val < ℓ + n1 then 0
    else f_anc ⟨i.val - (ℓ + n1), by omega⟩ u
  have hsitePhi_lvl : ∀ i : Fin n, InDiagClifford p 1 hp.pos (k + 1) (sitePhi i) := by
    intro i
    by_cases h1 : i.val < ℓ
    · simp only [sitePhi, h1, ↓reduceDIte]; exact hf_std_lvl ⟨i.val, h1⟩
    · by_cases h2 : i.val < ℓ + n1
      · simp only [sitePhi, h1, h2, ↓reduceDIte]; exact inDiagClifford_zero_fun hp.pos
      · simp only [sitePhi, h1, h2, ↓reduceDIte]; exact hf_anc_lvl ⟨i.val - (ℓ + n1), by omega⟩
  let shiftV : Fin ℓ → Vec p n := fun j =>
    packTriple (vecBasis hp.pos j)
      (fun a => M a j)
      (fun b => N b j)
  let genG : Fin ℓ → OnSiteStabOp p n k hp.pos := fun j =>
    { shift := shiftV j
      sitePhases := fun i => delta hp.pos (fun _ => shiftV j i) (sitePhi i)
      level_ok := fun i => hsitePhi_lvl i (fun _ => shiftV j i) }
  let gens : List (OnSiteStabOp p n k hp.pos) :=
    (List.finRange ℓ).map genG ++ (List.finRange n1).map genP ++ (List.finRange r).map genQ
  refine ⟨N, gens, ?_, ?_⟩
  · simp [gens, n, r]; omega
  · intro K R
    -- Helper: total on-site phase Φ(y) = ∑_{i < n} sitePhi i (y i)
    let totPhi : Vec p n → QPhase := fun y =>
      QPhase.sumList (List.finRange n) (fun i => sitePhi i (fun _ => y i))
    -- Helper: evaluate genP a total phase on y!
    have hP_phase : ∀ (a : Fin n1) (y : Vec p n),
        QPhase.EqMod1
          (QPhase.sumList (List.finRange n) (fun i => (genP a).sitePhases i (fun _ => y i)))
          (QPhase.mkFrac (((projMid y a).val : Int) - ((matVecAffine hp.pos M c (projFirst y) a).val : Int)) p hp.pos) := by
      intro a y
      -- Split sumList (List.finRange n) into first ℓ + middle n1 + last r using helper sumList_finRange_eq_sumQ!
      have hsum_P : QPhase.EqMod1
          (QPhase.sumList (List.finRange n) (fun i => (genP a).sitePhases i (fun _ => y i)))
          (QPhase.mkFrac (((y ⟨ℓ + a.val, by omega⟩).val : Int) - ((c a).val : Int) -
            (sumNat ℓ (fun j => if h : j < ℓ then (M a ⟨j, h⟩).val * (y ⟨j, by omega⟩).val else 0) : Int)) p hp.pos) := by
        -- Prove by induction on m ≤ n via eqMod1_sumQ_eq_sumList_finRange!
        have hq := eqMod1_sumQ_eq_sumList_finRange n (fun i => (genP a).sitePhases i (fun _ => y i))
        refine QPhase.eqMod1_trans (QPhase.eqMod1_symm hq) ?_
        have hgo : ∀ m, m ≤ n →
            QPhase.EqMod1
              (QPhase.sumQ m (fun idx => if h : idx < n then (genP a).sitePhases ⟨idx, h⟩ (fun _ => y ⟨idx, h⟩) else 0))
              (QPhase.mkFrac
                ((if ℓ + a.val < m then ((y ⟨ℓ + a.val, by omega⟩).val : Int) - ((c a).val : Int) else 0) -
                 (sumNat (min m ℓ) (fun j => if h : j < ℓ then (M a ⟨j, h⟩).val * (y ⟨j, by omega⟩).val else 0) : Int))
                p hp.pos) := by
          intro m; induction m with
          | zero =>
            intro _; simp only [QPhase.sumQ]
            exact QPhase.eqMod1_of_eqQ (by change 0 * (p : Int) = (0 - 0) * (1 : Int); grind)
          | succ t iht =>
            intro ht
            have ht_n : t < n := by omega
            simp only [QPhase.sumQ, ht_n, ↓reduceDIte]
            refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (iht (by omega)) (QPhase.eqMod1_refl _)) ?_
            by_cases htℓ : t < ℓ
            · have hmin1 : min t ℓ = t := Nat.min_eq_left (by omega)
              have hmin2 : min (t + 1) ℓ = t + 1 := Nat.min_eq_left (by omega)
              have hlt1 : ¬(ℓ + a.val < t) := by omega
              have hlt2 : ¬(ℓ + a.val < t + 1) := by omega
              simp only [genP, htℓ, ↓reduceDIte, hmin1, hmin2, hlt1, hlt2, ↓reduceIte, sumNat]
              apply QPhase.eqMod1_of_eqQ
              change ((0 - (sumNat t (fun j => if h : j < ℓ then (M a ⟨j, h⟩).val * (y ⟨j, by omega⟩).val else 0) : Int)) * (p : Int) +
                      (-((M a ⟨t, htℓ⟩).val : Int) * ((y ⟨t, ht_n⟩).val : Int) + 0) * (p : Int)) * (p : Int) =
                     (0 - ((sumNat t (fun j => if h : j < ℓ then (M a ⟨j, h⟩).val * (y ⟨j, by omega⟩).val else 0) +
                            (M a ⟨t, htℓ⟩).val * (y ⟨t, ht_n⟩).val : Nat) : Int)) * ((p * p : Nat) : Int)
              simp only [Int.natCast_add, Int.natCast_mul]; grind
            · have hmin1 : min t ℓ = ℓ := Nat.min_eq_right (by omega)
              have hmin2 : min (t + 1) ℓ = ℓ := Nat.min_eq_right (by omega)
              by_cases hta : t = ℓ + a.val
              · have hlt1 : ¬(ℓ + a.val < t) := by omega
                have hlt2 : ℓ + a.val < t + 1 := by omega
                simp only [genP, htℓ, ↓reduceDIte, hmin1, hmin2, hlt1, hlt2, ↓reduceIte]
                simp only [hta, ↓reduceIte]
                apply QPhase.eqMod1_of_eqQ
                change ((0 - (sumNat ℓ (fun j => if h : j < ℓ then (M a ⟨j, h⟩).val * (y ⟨j, by omega⟩).val else 0) : Int)) * (p : Int) +
                        (1 * ((y ⟨ℓ + a.val, by omega⟩).val : Int) + (-((c a).val : Int))) * (p : Int)) * (p : Int) =
                       (((y ⟨ℓ + a.val, by omega⟩).val : Int) - ((c a).val : Int) -
                        (sumNat ℓ (fun j => if h : j < ℓ then (M a ⟨j, h⟩).val * (y ⟨j, by omega⟩).val else 0) : Int)) * ((p * p : Nat) : Int)
                simp only [Int.natCast_mul]; grind
              · have hiff : (ℓ + a.val < t + 1) ↔ (ℓ + a.val < t) := by omega
                simp only [genP, htℓ, hta, ↓reduceDIte, ↓reduceIte, hmin1, hmin2, hiff]
                exact QPhase.eqMod1_add_zero _
        have hfull := hgo n (Nat.le_refl n)
        have hmin_n : min n ℓ = ℓ := Nat.min_eq_right (by omega)
        have ha_lt : ℓ + a.val < n := by omega
        simpa only [hmin_n, ha_lt, ↓reduceIte] using hfull
      refine QPhase.eqMod1_trans hsum_P ?_
      -- Differ by a multiple of p inside numerator / p!
      dsimp only [projMid, projFirst, matVecAffine, vecDot]
      let S := sumNat ℓ (fun j => if h : j < ℓ then (M a ⟨j, h⟩).val * (y ⟨j, by omega⟩).val else 0)
      have hmod_eq : (((S % p + (c a).val) % p : Nat) : Int) +
          ((S / p + (S % p + (c a).val) / p : Nat) : Int) * (p : Int) = (S : Int) + ((c a).val : Int) := by
        have h1 := Nat.div_add_mod S p
        have h2 := Nat.div_add_mod (S % p + (c a).val) p
        have h3 : ((S % p + (c a).val) % p) + (S / p + (S % p + (c a).val) / p) * p = S + (c a).val := by
          rw [Nat.add_mul, Nat.mul_comm (S / p) p, Nat.mul_comm ((S % p + (c a).val) / p) p]; omega
        have h4 : ((((S % p + (c a).val) % p + (S / p + (S % p + (c a).val) / p) * p : Nat)) : Int) =
                  ((S + (c a).val : Nat) : Int) := congrArg Nat.cast h3
        simpa only [Int.natCast_add, Int.natCast_mul] using h4
      refine ⟨-((S / p + (S % p + (c a).val) / p : Nat) : Int), ?_⟩
      change (((y ⟨ℓ + a.val, by omega⟩).val : Int) - ((c a).val : Int) - (S : Int)) * (p : Int) -
             (((y ⟨ℓ + a.val, by omega⟩).val : Int) - (((S % p + (c a).val) % p : Nat) : Int)) * (p : Int) =
             -((S / p + (S % p + (c a).val) / p : Nat) : Int) * ((p : Int) * (p : Int))
      grind
    -- Helper: evaluate genQ b total phase on y!
    have hQ_phase : ∀ (b : Fin r) (y : Vec p n),
        QPhase.EqMod1
          (QPhase.sumList (List.finRange n) (fun i => (genQ b).sitePhases i (fun _ => y i)))
          (QPhase.mkFrac (((projLast y b).val : Int) - ((matVecAffine hp.pos N (vecZero p r hp.pos) (projFirst y) b).val : Int)) p hp.pos) := by
      intro b y
      have hsum_Q : QPhase.EqMod1
          (QPhase.sumList (List.finRange n) (fun i => (genQ b).sitePhases i (fun _ => y i)))
          (QPhase.mkFrac (((y ⟨ℓ + n1 + b.val, by omega⟩).val : Int) -
            (sumNat ℓ (fun j => if h : j < ℓ then (N b ⟨j, h⟩).val * (y ⟨j, by omega⟩).val else 0) : Int)) p hp.pos) := by
        have hq := eqMod1_sumQ_eq_sumList_finRange n (fun i => (genQ b).sitePhases i (fun _ => y i))
        refine QPhase.eqMod1_trans (QPhase.eqMod1_symm hq) ?_
        have hgo : ∀ m, m ≤ n →
            QPhase.EqMod1
              (QPhase.sumQ m (fun idx => if h : idx < n then (genQ b).sitePhases ⟨idx, h⟩ (fun _ => y ⟨idx, h⟩) else 0))
              (QPhase.mkFrac
                ((if ℓ + n1 + b.val < m then ((y ⟨ℓ + n1 + b.val, by omega⟩).val : Int) else 0) -
                 (sumNat (min m ℓ) (fun j => if h : j < ℓ then (N b ⟨j, h⟩).val * (y ⟨j, by omega⟩).val else 0) : Int))
                p hp.pos) := by
          intro m; induction m with
          | zero =>
            intro _; simp only [QPhase.sumQ]
            exact QPhase.eqMod1_of_eqQ (by change 0 * (p : Int) = (0 - 0) * (1 : Int); grind)
          | succ t iht =>
            intro ht
            have ht_n : t < n := by omega
            simp only [QPhase.sumQ, ht_n, ↓reduceDIte]
            refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (iht (by omega)) (QPhase.eqMod1_refl _)) ?_
            by_cases htℓ : t < ℓ
            · have hmin1 : min t ℓ = t := Nat.min_eq_left (by omega)
              have hmin2 : min (t + 1) ℓ = t + 1 := Nat.min_eq_left (by omega)
              have hlt1 : ¬(ℓ + n1 + b.val < t) := by omega
              have hlt2 : ¬(ℓ + n1 + b.val < t + 1) := by omega
              simp only [genQ, htℓ, ↓reduceDIte, hmin1, hmin2, hlt1, hlt2, ↓reduceIte, sumNat]
              apply QPhase.eqMod1_of_eqQ
              change ((0 - (sumNat t (fun j => if h : j < ℓ then (N b ⟨j, h⟩).val * (y ⟨j, by omega⟩).val else 0) : Int)) * (p : Int) +
                      (-((N b ⟨t, htℓ⟩).val : Int) * ((y ⟨t, ht_n⟩).val : Int) + 0) * (p : Int)) * (p : Int) =
                     (0 - ((sumNat t (fun j => if h : j < ℓ then (N b ⟨j, h⟩).val * (y ⟨j, by omega⟩).val else 0) +
                            (N b ⟨t, htℓ⟩).val * (y ⟨t, ht_n⟩).val : Nat) : Int)) * ((p * p : Nat) : Int)
              simp only [Int.natCast_add, Int.natCast_mul]; grind
            · have hmin1 : min t ℓ = ℓ := Nat.min_eq_right (by omega)
              have hmin2 : min (t + 1) ℓ = ℓ := Nat.min_eq_right (by omega)
              by_cases htb : t = ℓ + n1 + b.val
              · have hlt1 : ¬(ℓ + n1 + b.val < t) := by omega
                have hlt2 : ℓ + n1 + b.val < t + 1 := by omega
                simp only [genQ, htℓ, ↓reduceDIte, hmin1, hmin2, hlt1, hlt2, ↓reduceIte]
                simp only [htb, ↓reduceIte]
                apply QPhase.eqMod1_of_eqQ
                change ((0 - (sumNat ℓ (fun j => if h : j < ℓ then (N b ⟨j, h⟩).val * (y ⟨j, by omega⟩).val else 0) : Int)) * (p : Int) +
                        (1 * ((y ⟨ℓ + n1 + b.val, by omega⟩).val : Int) + 0) * (p : Int)) * (p : Int) =
                       (((y ⟨ℓ + n1 + b.val, by omega⟩).val : Int) -
                        (sumNat ℓ (fun j => if h : j < ℓ then (N b ⟨j, h⟩).val * (y ⟨j, by omega⟩).val else 0) : Int)) * ((p * p : Nat) : Int)
                simp only [Int.natCast_mul]; grind
              · have hiff : (ℓ + n1 + b.val < t + 1) ↔ (ℓ + n1 + b.val < t) := by omega
                simp only [genQ, htℓ, htb, ↓reduceDIte, ↓reduceIte, hmin1, hmin2, hiff]
                exact QPhase.eqMod1_add_zero _
        have hfull := hgo n (Nat.le_refl n)
        have hmin_n : min n ℓ = ℓ := Nat.min_eq_right (by omega)
        have hb_lt : ℓ + n1 + b.val < n := by omega
        simpa only [hmin_n, hb_lt, ↓reduceIte] using hfull
      refine QPhase.eqMod1_trans hsum_Q ?_
      dsimp only [projLast, projFirst, matVecAffine, vecDot, vecZero]
      let S := sumNat ℓ (fun j => if h : j < ℓ then (N b ⟨j, h⟩).val * (y ⟨j, by omega⟩).val else 0)
      have hmod_eq : (((S % p + 0) % p : Nat) : Int) + ((S / p : Nat) : Int) * (p : Int) = (S : Int) := by
        have h1 := Nat.div_add_mod S p
        have h2 : (S % p + 0) % p = S % p := by rw [Nat.add_zero, Nat.mod_mod]
        rw [h2]
        have h3 : ((S % p + (S / p) * p : Nat) : Int) = (S : Int) := by
          congr 1; rw [Nat.mul_comm]; omega
        simpa only [Int.natCast_add, Int.natCast_mul] using h3
      refine ⟨-((S / p : Nat) : Int), ?_⟩
      change (((y ⟨ℓ + n1 + b.val, by omega⟩).val : Int) - (S : Int)) * (p : Int) -
             (((y ⟨ℓ + n1 + b.val, by omega⟩).val : Int) - (((S % p + 0) % p : Nat) : Int)) * (p : Int) =
             -((S / p : Nat) : Int) * ((p : Int) * (p : Int))
      grind
    -- Helper: genG j acts LITERALLY as `U X(shiftV j) U†`, i.e., `χ(totPhi y - totPhi (y - shiftV j)) * ψ(y - shiftV j)`!
    have hG_act : ∀ (j : Fin ℓ) (ψ : Vec p n → K) (y : Vec p n),
        (genG j).act R ψ y = R.mul (R.chi (totPhi y - totPhi (vecSub hp.pos y (shiftV j)))) (ψ (vecSub hp.pos y (shiftV j))) := by
      intro j ψ y
      unfold OnSiteStabOp.act
      dsimp only
      congr 1
      apply R.chi_congr
      -- sumList (delta (shiftV j i) (sitePhi i) (y - shiftV j)_i) ≡ totPhi y - totPhi (y - shiftV j)!
      have hsub_add : vecAdd hp.pos (vecSub hp.pos y (shiftV j)) (shiftV j) = y := by
        funext i; apply Fin.ext; simp only [vecAdd, vecSub]
        have hy := (y i).isLt; have hs := (shiftV j i).isLt
        rw [Nat.mod_add_mod]
        have : (y i).val + p - (shiftV j i).val + (shiftV j i).val = (y i).val + p := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
      have hterm : ∀ i ∈ List.finRange n,
          QPhase.EqMod1 ((genG j).sitePhases i (fun _ => vecSub hp.pos y (shiftV j) i))
            (sitePhi i (fun _ => y i) - sitePhi i (fun _ => vecSub hp.pos y (shiftV j) i)) := by
        intro i _
        dsimp only [genG, delta]
        have harg : vecAdd hp.pos (fun _ : Fin 1 => vecSub hp.pos y (shiftV j) i) (fun _ : Fin 1 => shiftV j i) = (fun _ : Fin 1 => y i) := by
          funext _; exact congrFun hsub_add i
        rw [harg]
        exact QPhase.eqMod1_refl _
      exact QPhase.eqMod1_trans (QPhase.eqMod1_sumList_congr hterm) (QPhase.eqMod1_sumList_sub (List.finRange n) _ _)
    -- Helper: on the linear subspace V = {y_M = M y_1 + c ∧ y_N = N y_1}, totPhi y ≡ φ (projFirst y)!
    have htotPhi_on_V : ∀ y : Vec p n,
        projMid y = matVecAffine hp.pos M c (projFirst y) →
        projLast y = matVecAffine hp.pos N (vecZero p r hp.pos) (projFirst y) →
        QPhase.EqMod1 (totPhi y) (φ (projFirst y)) := by
      intro y hM hN
      -- Split totPhi y = sumList (finRange ℓ) f_std + sumList (finRange r) f_anc!
      have hsplit_phi : QPhase.EqMod1 (totPhi y)
          (QPhase.sumList (List.finRange ℓ) (fun i => f_std i (fun _ => projFirst y i)) +
           QPhase.sumList (List.finRange r) (fun b => f_anc b (fun _ => projLast y b))) := by
        have hq := eqMod1_sumQ_eq_sumList_finRange n (fun i => sitePhi i (fun _ => y i))
        have hq1 := eqMod1_sumQ_eq_sumList_finRange ℓ (fun i => f_std i (fun _ => projFirst y i))
        have hq2 := eqMod1_sumQ_eq_sumList_finRange r (fun b => f_anc b (fun _ => projLast y b))
        refine QPhase.eqMod1_trans (QPhase.eqMod1_symm hq) ?_
        refine QPhase.eqMod1_trans ?_ (QPhase.eqMod1_add_congr hq1 hq2)
        have hgo : ∀ m, m ≤ n →
            QPhase.EqMod1
              (QPhase.sumQ m (fun idx => if h : idx < n then sitePhi ⟨idx, h⟩ (fun _ => y ⟨idx, h⟩) else 0))
              (QPhase.sumQ (min m ℓ) (fun j => if h : j < ℓ then f_std ⟨j, h⟩ (fun _ => projFirst y ⟨j, h⟩) else 0) +
               QPhase.sumQ (m - (ℓ + n1)) (fun b => if h : b < r then f_anc ⟨b, h⟩ (fun _ => projLast y ⟨b, h⟩) else 0)) := by
          intro m; induction m with
          | zero =>
            intro _; simp only [QPhase.sumQ, Nat.zero_sub]
            exact QPhase.eqMod1_symm (QPhase.eqMod1_add_zero 0)
          | succ t iht =>
            intro ht
            have ht_n : t < n := by omega
            simp only [QPhase.sumQ, ht_n, ↓reduceDIte]
            refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (iht (by omega)) (QPhase.eqMod1_refl _)) ?_
            by_cases ht1 : t < ℓ
            · have hm1 : min t ℓ = t := Nat.min_eq_left (by omega)
              have hm2 : min (t + 1) ℓ = t + 1 := Nat.min_eq_left (by omega)
              have hs1 : t - (ℓ + n1) = 0 := by omega
              have hs2 : t + 1 - (ℓ + n1) = 0 := by omega
              simp only [sitePhi, ht1, ↓reduceDIte, hm1, hm2, hs1, hs2, QPhase.sumQ, projFirst]
              refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (QPhase.eqMod1_add_zero _) (QPhase.eqMod1_refl _)) ?_
              exact QPhase.eqMod1_symm (QPhase.eqMod1_add_zero _)
            · by_cases ht2 : t < ℓ + n1
              · have hm1 : min t ℓ = ℓ := Nat.min_eq_right (by omega)
                have hm2 : min (t + 1) ℓ = ℓ := Nat.min_eq_right (by omega)
                have hs1 : t - (ℓ + n1) = 0 := by omega
                have hs2 : t + 1 - (ℓ + n1) = 0 := by omega
                simp only [sitePhi, ht1, ht2, ↓reduceDIte, hm1, hm2, hs1, hs2]
                exact QPhase.eqMod1_add_zero _
              · have hm1 : min t ℓ = ℓ := Nat.min_eq_right (by omega)
                have hm2 : min (t + 1) ℓ = ℓ := Nat.min_eq_right (by omega)
                have hs2 : t + 1 - (ℓ + n1) = (t - (ℓ + n1)) + 1 := by omega
                have hbr : t - (ℓ + n1) < r := by omega
                simp only [sitePhi, ht1, ht2, ↓reduceDIte, hm1, hm2, hs2, QPhase.sumQ, hbr, projLast]
                have hfin : (⟨ℓ + n1 + (t - (ℓ + n1)), by omega⟩ : Fin n) = ⟨t, ht_n⟩ :=
                  Fin.ext (show ℓ + n1 + (t - (ℓ + n1)) = t by omega)
                rw [hfin]
                exact QPhase.eqMod1_add_assoc _ _ _
        have hfull := hgo n (Nat.le_refl n)
        have hm : min n ℓ = ℓ := Nat.min_eq_right (by omega)
        have hs : n - (ℓ + n1) = r := by dsimp only [n]; omega
        simpa only [hm, hs] using hfull
      refine QPhase.eqMod1_trans hsplit_phi ?_
      -- Replace projLast y b by vecDot (N b) (projFirst y) using hN!
      have hN_dot : ∀ b : Fin r, projLast y b = vecDot hp.pos (N b) (projFirst y) := by
        intro b; rw [hN]; apply Fin.ext
        simp only [matVecAffine, vecZero, Nat.add_zero, Nat.mod_eq_of_lt (vecDot _ _ _).isLt]
      have hlast : QPhase.EqMod1
          (QPhase.sumList (List.finRange r) (fun b => f_anc b (fun _ => projLast y b)))
          (QPhase.sumList (List.finRange r) (fun b => f_anc b (fun _ => vecDot hp.pos (N b) (projFirst y)))) := by
        apply QPhase.eqMod1_sumList_congr; intro b _; rw [hN_dot b]; exact QPhase.eqMod1_refl _
      exact QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (QPhase.eqMod1_refl _) hlast)
        (QPhase.eqMod1_symm (hrecon (projFirst y)))
    -- Helper: shiftV j shifts `(y_1, y_M, y_N)` preserving parity checks `(P_a, Q_b)` mod 1 and subspace membership!
    have hvecSub_zero : ∀ y : Vec p n, vecSub hp.pos y (vecZero p n hp.pos) = y := by
      intro y; funext i; apply Fin.ext
      simp only [vecSub, vecZero, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (y i).isLt]
    have hvecSub_comm : ∀ (y v1 v2 : Vec p n), vecSub hp.pos (vecSub hp.pos y v1) v2 = vecSub hp.pos (vecSub hp.pos y v2) v1 := by
      intro y v1 v2; funext i; apply Fin.ext
      simp only [vecSub]
      have hy := (y i).isLt; have h1 := (v1 i).isLt; have h2 := (v2 i).isLt
      have hmod1 : (((y i).val + p - (v1 i).val) % p + p - (v2 i).val) % p =
                   ((y i).val + 2 * p - (v1 i).val - (v2 i).val) % p := by
        have hd := Nat.div_add_mod ((y i).val + p - (v1 i).val) p
        have hlt := Nat.mod_lt ((y i).val + p - (v1 i).val) hp.pos
        by_cases hge : (y i).val ≥ (v1 i).val
        · have hrew : (y i).val + p - (v1 i).val = ((y i).val - (v1 i).val) + p := by omega
          have hmod_lt : ((y i).val - (v1 i).val) % p = (y i).val - (v1 i).val := Nat.mod_eq_of_lt (by omega)
          rw [hrew, Nat.add_mod_right, hmod_lt]
          have hrew2 : (y i).val + 2 * p - (v1 i).val - (v2 i).val =
                       ((y i).val - (v1 i).val + p - (v2 i).val) + p := by omega
          rw [hrew2, Nat.add_mod_right]
        · have hmod_lt : ((y i).val + p - (v1 i).val) % p = (y i).val + p - (v1 i).val := Nat.mod_eq_of_lt (by omega)
          rw [hmod_lt]
          have hrew2 : (y i).val + 2 * p - (v1 i).val - (v2 i).val =
                       ((y i).val + p - (v1 i).val + p - (v2 i).val) := by omega
          rw [hrew2]
      have hmod2 : (((y i).val + p - (v2 i).val) % p + p - (v1 i).val) % p =
                   ((y i).val + 2 * p - (v2 i).val - (v1 i).val) % p := by
        by_cases hge : (y i).val ≥ (v2 i).val
        · have hrew : (y i).val + p - (v2 i).val = ((y i).val - (v2 i).val) + p := by omega
          have hmod_lt : ((y i).val - (v2 i).val) % p = (y i).val - (v2 i).val := Nat.mod_eq_of_lt (by omega)
          rw [hrew, Nat.add_mod_right, hmod_lt]
          have hrew2 : (y i).val + 2 * p - (v2 i).val - (v1 i).val =
                       ((y i).val - (v2 i).val + p - (v1 i).val) + p := by omega
          rw [hrew2, Nat.add_mod_right]
        · have hmod_lt : ((y i).val + p - (v2 i).val) % p = (y i).val + p - (v2 i).val := Nat.mod_eq_of_lt (by omega)
          rw [hmod_lt]
          have hrew2 : (y i).val + 2 * p - (v2 i).val - (v1 i).val =
                       ((y i).val + p - (v2 i).val + p - (v1 i).val) := by omega
          rw [hrew2]
      rw [hmod1, hmod2]
      congr 1; omega
    have hdot_sub_basis : ∀ (w x : Vec p ℓ) (j : Fin ℓ),
        (vecDot hp.pos w (vecSub hp.pos x (vecBasis hp.pos j))).val =
        ((vecDot hp.pos w x).val + p - (w j).val) % p := by
      intro w x j
      have hadd : vecAdd hp.pos (vecSub hp.pos x (vecBasis hp.pos j)) (vecBasis hp.pos j) = x := by
        funext i; apply Fin.ext; simp only [vecAdd, vecSub]
        have hx := (x i).isLt; have hb := (vecBasis hp.pos j i).isLt
        rw [Nat.mod_add_mod]
        have : (x i).val + p - (vecBasis hp.pos j i).val + (vecBasis hp.pos j i).val = (x i).val + p := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
      have hdb : vecDot hp.pos w (vecBasis hp.pos j) = w j := by
        rw [vecDot_comm]; apply Fin.ext; simp only [vecDot]
        have h1 : ∀ m, sumNat m (fun k => if h : k < ℓ then (vecBasis hp.pos j ⟨k, h⟩).val * (w ⟨k, h⟩).val else 0) =
            if j.val < m then (1 % p) * (w j).val else 0 := by
          intro m; induction m with
          | zero => simp [sumNat]
          | succ k ihk =>
            simp only [sumNat, ihk]
            by_cases hkℓ : k < ℓ
            · simp only [hkℓ, ↓reduceDIte]
              by_cases hkj : k = j.val
              · have hfin : (⟨k, hkℓ⟩ : Fin ℓ) = j := Fin.ext hkj
                simp only [hfin, vecBasis, ↓reduceIte, show ¬(j.val < k) by omega, show j.val < k + 1 by omega, Nat.zero_add]
              · have hne : (⟨k, hkℓ⟩ : Fin ℓ) ≠ j := fun h => hkj (congrArg Fin.val h)
                simp only [vecBasis, hne, ↓reduceIte, Nat.zero_mul, Nat.add_zero, show (j.val < k + 1) ↔ (j.val < k) by omega]
            · simp only [hkℓ, ↓reduceDIte, show j.val < k by omega, show j.val < k + 1 by omega, ↓reduceIte, Nat.add_zero]
        rw [h1 ℓ]; simp only [j.isLt, ↓reduceIte]
        rw [Nat.mod_eq_of_lt (show 1 < p by have := hp.1; omega), Nat.one_mul, Nat.mod_eq_of_lt (w j).isLt]
      have hsum := vecDot_add_right hp.pos w (vecSub hp.pos x (vecBasis hp.pos j)) (vecBasis hp.pos j)
      rw [hadd, hdb] at hsum
      apply mod_add_cancel (S := (w j).val) hp.pos (vecDot _ _ _).isLt (Nat.mod_lt _ hp.pos)
      rw [Nat.add_comm (w j).val _, ← hsum, Nat.add_mod_mod]
      have hwj := (w j).isLt; have hdx := (vecDot hp.pos w x).isLt
      have hrew : (w j).val + ((vecDot hp.pos w x).val + p - (w j).val) = (vecDot hp.pos w x).val + p := by omega
      rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt hdx]
    have hP_shift_inv : ∀ (a : Fin n1) (j : Fin ℓ) (y : Vec p n),
        QPhase.EqMod1
          (QPhase.mkFrac (((projMid (vecSub hp.pos y (shiftV j)) a).val : Int) -
                          ((matVecAffine hp.pos M c (projFirst (vecSub hp.pos y (shiftV j))) a).val : Int)) p hp.pos)
          (QPhase.mkFrac (((projMid y a).val : Int) - ((matVecAffine hp.pos M c (projFirst y) a).val : Int)) p hp.pos) := by
      intro a j y
      -- Both numerators equal (projMid y a - (M a · projFirst y + c a)) mod p!
      have hpf : projFirst (vecSub hp.pos y (shiftV j)) = vecSub hp.pos (projFirst y) (vecBasis hp.pos j) := by
        funext i; apply Fin.ext; simp [projFirst, vecSub, shiftV, packTriple, i.isLt]
      have hpm : (projMid (vecSub hp.pos y (shiftV j)) a).val = ((projMid y a).val + p - (M a j).val) % p := by
        simp [projMid, vecSub, shiftV, packTriple, show ¬(ℓ + a.val < ℓ) by omega, show ℓ + a.val < ℓ + n1 by omega]
      have hma : (matVecAffine hp.pos M c (projFirst (vecSub hp.pos y (shiftV j))) a).val =
                 ((matVecAffine hp.pos M c (projFirst y) a).val + p - (M a j).val) % p := by
        rw [hpf]
        simp only [matVecAffine, hdot_sub_basis]
        have hdx := (vecDot hp.pos (M a) (projFirst y)).isLt
        have hca := (c a).isLt
        have hmj := (M a j).isLt
        -- Both sides are ((dx + ca + p - mj) % p)!
        have hL : (((vecDot hp.pos (M a) (projFirst y)).val + p - (M a j).val) % p + (c a).val) % p =
                  ((vecDot hp.pos (M a) (projFirst y)).val + (c a).val + p - (M a j).val) % p := by
          rw [Nat.mod_add_mod]; congr 1; omega
        have hR : (((vecDot hp.pos (M a) (projFirst y)).val + (c a).val) % p + p - (M a j).val) % p =
                  ((vecDot hp.pos (M a) (projFirst y)).val + (c a).val + p - (M a j).val) % p := by
          by_cases hlt : (vecDot hp.pos (M a) (projFirst y)).val + (c a).val < p
          · rw [Nat.mod_eq_of_lt hlt]
          · have hrew1 : (vecDot hp.pos (M a) (projFirst y)).val + (c a).val =
                         ((vecDot hp.pos (M a) (projFirst y)).val + (c a).val - p) + p := by omega
            have hmod_lt : ((vecDot hp.pos (M a) (projFirst y)).val + (c a).val - p) % p =
                           (vecDot hp.pos (M a) (projFirst y)).val + (c a).val - p := Nat.mod_eq_of_lt (by omega)
            rw [hrew1, Nat.add_mod_right, hmod_lt]
            have hrew2 : ((vecDot hp.pos (M a) (projFirst y)).val + (c a).val - p) + p + p - (M a j).val =
                         (((vecDot hp.pos (M a) (projFirst y)).val + (c a).val - p) + p - (M a j).val) + p := by omega
            rw [hrew2, Nat.add_mod_right]
        rw [hL, hR]
      rw [hpm, hma]
      -- For any A, B, s < p: ((A+p-s)%p - (B+p-s)%p) / p ≡ (A - B) / p (mod 1)!
      have hmod_diff : ∀ A B s : Nat, A < p → B < p → s < p →
          QPhase.EqMod1 (QPhase.mkFrac ((((A + p - s) % p : Nat) : Int) - (((B + p - s) % p : Nat) : Int)) p hp.pos)
                        (QPhase.mkFrac ((A : Int) - (B : Int)) p hp.pos) := by
        intro A B s hA hB hs
        have h1 : (((A + p - s) % p : Nat) : Int) + (((A + p - s) / p : Nat) : Int) * (p : Int) = (A : Int) + (p : Int) - (s : Int) := by
          have hd := Nat.div_add_mod (A + p - s) p
          have hcast : ((p * ((A + p - s) / p) + (A + p - s) % p : Nat) : Int) = ((A + p - s : Nat) : Int) := congrArg Nat.cast hd
          simp only [Int.natCast_add, Int.natCast_mul] at hcast
          have hsub : ((A + p - s : Nat) : Int) = (A : Int) + (p : Int) - (s : Int) := by omega
          grind
        have h2 : (((B + p - s) % p : Nat) : Int) + (((B + p - s) / p : Nat) : Int) * (p : Int) = (B : Int) + (p : Int) - (s : Int) := by
          have hd := Nat.div_add_mod (B + p - s) p
          have hcast : ((p * ((B + p - s) / p) + (B + p - s) % p : Nat) : Int) = ((B + p - s : Nat) : Int) := congrArg Nat.cast hd
          simp only [Int.natCast_add, Int.natCast_mul] at hcast
          have hsub : ((B + p - s : Nat) : Int) = (B : Int) + (p : Int) - (s : Int) := by omega
          grind
        refine ⟨(((B + p - s) / p : Nat) : Int) - (((A + p - s) / p : Nat) : Int), ?_⟩
        change ((((A + p - s) % p : Nat) : Int) - (((B + p - s) % p : Nat) : Int)) * (p : Int) -
               ((A : Int) - (B : Int)) * (p : Int) =
               ((((B + p - s) / p : Nat) : Int) - (((A + p - s) / p : Nat) : Int)) * ((p : Int) * (p : Int))
        grind
      exact hmod_diff _ _ _ (projMid y a).isLt (matVecAffine hp.pos M c (projFirst y) a).isLt (M a j).isLt
    have hQ_shift_inv : ∀ (b : Fin r) (j : Fin ℓ) (y : Vec p n),
        QPhase.EqMod1
          (QPhase.mkFrac (((projLast (vecSub hp.pos y (shiftV j)) b).val : Int) -
                          ((matVecAffine hp.pos N (vecZero p r hp.pos) (projFirst (vecSub hp.pos y (shiftV j))) b).val : Int)) p hp.pos)
          (QPhase.mkFrac (((projLast y b).val : Int) - ((matVecAffine hp.pos N (vecZero p r hp.pos) (projFirst y) b).val : Int)) p hp.pos) := by
      intro b j y
      have hpf : projFirst (vecSub hp.pos y (shiftV j)) = vecSub hp.pos (projFirst y) (vecBasis hp.pos j) := by
        funext i; apply Fin.ext; simp [projFirst, vecSub, shiftV, packTriple, i.isLt]
      have hpl : (projLast (vecSub hp.pos y (shiftV j)) b).val = ((projLast y b).val + p - (N b j).val) % p := by
        simp [projLast, vecSub, shiftV, packTriple, show ¬(ℓ + n1 + b.val < ℓ) by omega,
              show ¬(ℓ + n1 + b.val < ℓ + n1) by omega]
      have hna : (matVecAffine hp.pos N (vecZero p r hp.pos) (projFirst (vecSub hp.pos y (shiftV j))) b).val =
                 ((matVecAffine hp.pos N (vecZero p r hp.pos) (projFirst y) b).val + p - (N b j).val) % p := by
        rw [hpf]
        simp only [matVecAffine, vecZero, Nat.add_zero, hdot_sub_basis,
                   Nat.mod_eq_of_lt (Nat.mod_lt _ hp.pos), Nat.mod_eq_of_lt (vecDot _ _ _).isLt]
      rw [hpl, hna]
      have hmod_diff : ∀ A B s : Nat, A < p → B < p → s < p →
          QPhase.EqMod1 (QPhase.mkFrac ((((A + p - s) % p : Nat) : Int) - (((B + p - s) % p : Nat) : Int)) p hp.pos)
                        (QPhase.mkFrac ((A : Int) - (B : Int)) p hp.pos) := by
        intro A B s hA hB hs
        have h1 : (((A + p - s) % p : Nat) : Int) + (((A + p - s) / p : Nat) : Int) * (p : Int) = (A : Int) + (p : Int) - (s : Int) := by
          have hd := Nat.div_add_mod (A + p - s) p
          have hcast : ((p * ((A + p - s) / p) + (A + p - s) % p : Nat) : Int) = ((A + p - s : Nat) : Int) := congrArg Nat.cast hd
          simp only [Int.natCast_add, Int.natCast_mul] at hcast
          have hsub : ((A + p - s : Nat) : Int) = (A : Int) + (p : Int) - (s : Int) := by omega
          grind
        have h2 : (((B + p - s) % p : Nat) : Int) + (((B + p - s) / p : Nat) : Int) * (p : Int) = (B : Int) + (p : Int) - (s : Int) := by
          have hd := Nat.div_add_mod (B + p - s) p
          have hcast : ((p * ((B + p - s) / p) + (B + p - s) % p : Nat) : Int) = ((B + p - s : Nat) : Int) := congrArg Nat.cast hd
          simp only [Int.natCast_add, Int.natCast_mul] at hcast
          have hsub : ((B + p - s : Nat) : Int) = (B : Int) + (p : Int) - (s : Int) := by omega
          grind
        refine ⟨(((B + p - s) / p : Nat) : Int) - (((A + p - s) / p : Nat) : Int), ?_⟩
        change ((((A + p - s) % p : Nat) : Int) - (((B + p - s) % p : Nat) : Int)) * (p : Int) -
               ((A : Int) - (B : Int)) * (p : Int) =
               ((((B + p - s) / p : Nat) : Int) - (((A + p - s) / p : Nat) : Int)) * ((p : Int) * (p : Int))
        grind
      exact hmod_diff _ _ _ (projLast y b).isLt (matVecAffine hp.pos N (vecZero p r hp.pos) (projFirst y) b).isLt (N b j).isLt
    have hdiff_zero_iff : ∀ A B : Nat, A < p → B < p →
        (QPhase.EqMod1 (QPhase.mkFrac ((A : Int) - (B : Int)) p hp.pos) 0 ↔ A = B) := by
      intro A B hA hB
      rw [QPhase.eqMod1_zero_iff]
      change (∃ z : Int, (A : Int) - (B : Int) = z * (p : Int)) ↔ A = B
      constructor
      · rintro ⟨z, hz⟩
        have hz0 : z = 0 := by
          by_cases hzp : z ≥ 1
          · have : z * (p : Int) ≥ 1 * (p : Int) := Int.mul_le_mul_of_nonneg_right hzp (by omega)
            omega
          · by_cases hzn : z ≤ -1
            · have : z * (p : Int) ≤ (-1) * (p : Int) := Int.mul_le_mul_of_nonneg_right hzn (by omega)
              omega
            · omega
        subst hz0; omega
      · intro h; subst h; exact ⟨0, by simp⟩
    -- Subspace membership `V_aff` is preserved under shiftV j!
    let V_aff : Vec p n → Prop := fun y =>
      projMid y = matVecAffine hp.pos M c (projFirst y) ∧
      projLast y = matVecAffine hp.pos N (vecZero p r hp.pos) (projFirst y)
    have hV_shift : ∀ (j : Fin ℓ) (y : Vec p n), V_aff (vecSub hp.pos y (shiftV j)) ↔ V_aff y := by
      intro j y
      constructor <;> rintro ⟨hM, hN⟩ <;> refine ⟨funext (fun a => Fin.ext ?_), funext (fun b => Fin.ext ?_)⟩
      · have h1 := (hdiff_zero_iff _ _ (projMid _ a).isLt (matVecAffine _ _ _ _ a).isLt).mpr (congrArg Fin.val (congrFun hM a))
        exact (hdiff_zero_iff _ _ (projMid y a).isLt (matVecAffine _ _ _ _ a).isLt).mp
          (QPhase.eqMod1_trans (QPhase.eqMod1_symm (hP_shift_inv a j y)) h1)
      · have h1 := (hdiff_zero_iff _ _ (projLast _ b).isLt (matVecAffine _ _ _ _ b).isLt).mpr (congrArg Fin.val (congrFun hN b))
        exact (hdiff_zero_iff _ _ (projLast y b).isLt (matVecAffine _ _ _ _ b).isLt).mp
          (QPhase.eqMod1_trans (QPhase.eqMod1_symm (hQ_shift_inv b j y)) h1)
      · have h1 := (hdiff_zero_iff _ _ (projMid y a).isLt (matVecAffine _ _ _ _ a).isLt).mpr (congrArg Fin.val (congrFun hM a))
        exact (hdiff_zero_iff _ _ (projMid _ a).isLt (matVecAffine _ _ _ _ a).isLt).mp
          (QPhase.eqMod1_trans (hP_shift_inv a j y) h1)
      · have h1 := (hdiff_zero_iff _ _ (projLast y b).isLt (matVecAffine _ _ _ _ b).isLt).mpr (congrArg Fin.val (congrFun hN b))
        exact (hdiff_zero_iff _ _ (projLast _ b).isLt (matVecAffine _ _ _ _ b).isLt).mp
          (QPhase.eqMod1_trans (hQ_shift_inv b j y) h1)
    -- Helper: classify membership in `gens`!
    have hmem_gens : ∀ g ∈ gens, (∃ j, g = genG j) ∨ (∃ a, g = genP a) ∨ (∃ b, g = genQ b) := by
      intro g hg
      simp only [gens, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hg
      rcases hg with (⟨j, rfl⟩ | ⟨a, rfl⟩) | ⟨b, rfl⟩
      · exact Or.inl ⟨j, rfl⟩
      · exact Or.inr (Or.inl ⟨a, rfl⟩)
      · exact Or.inr (Or.inr ⟨b, rfl⟩)
    -- Action formulas for genP and genQ:
    have hP_act : ∀ (a : Fin n1) (ψ : Vec p n → K) (y : Vec p n),
        (genP a).act R ψ y = R.mul (R.chi (QPhase.mkFrac (((projMid y a).val : Int) - ((matVecAffine hp.pos M c (projFirst y) a).val : Int)) p hp.pos)) (ψ y) := by
      intro a ψ y
      unfold OnSiteStabOp.act
      change R.mul (R.chi (QPhase.sumList (List.finRange n) (fun i => (genP a).sitePhases i (fun _ => vecSub hp.pos y (vecZero p n hp.pos) i)))) (ψ (vecSub hp.pos y (vecZero p n hp.pos))) = _
      rw [hvecSub_zero]
      congr 1; exact R.chi_congr _ _ (hP_phase a y)
    have hQ_act : ∀ (b : Fin r) (ψ : Vec p n → K) (y : Vec p n),
        (genQ b).act R ψ y = R.mul (R.chi (QPhase.mkFrac (((projLast y b).val : Int) - ((matVecAffine hp.pos N (vecZero p r hp.pos) (projFirst y) b).val : Int)) p hp.pos)) (ψ y) := by
      intro b ψ y
      unfold OnSiteStabOp.act
      change R.mul (R.chi (QPhase.sumList (List.finRange n) (fun i => (genQ b).sitePhases i (fun _ => vecSub hp.pos y (vecZero p n hp.pos) i)))) (ψ (vecSub hp.pos y (vecZero p n hp.pos))) = _
      rw [hvecSub_zero]
      congr 1; exact R.chi_congr _ _ (hQ_phase b y)
    refine ⟨?_, ?_, ?_⟩
    · -- (1) Pairwise commuting (Abelian!)
      intro g1 hg1 g2 hg2 ψ y
      have hdiag_comm : ∀ (q1 q2 : QPhase) (v : K),
          R.mul (R.chi q1) (R.mul (R.chi q2) v) = R.mul (R.chi q2) (R.mul (R.chi q1) v) := by
        intro q1 q2 v; rw [← R.mul_assoc, R.mul_comm (R.chi q1) (R.chi q2), R.mul_assoc]
      rcases hmem_gens g1 hg1 with ⟨j1, rfl⟩ | ⟨a1, rfl⟩ | ⟨b1, rfl⟩ <;>
      rcases hmem_gens g2 hg2 with ⟨j2, rfl⟩ | ⟨a2, rfl⟩ | ⟨b2, rfl⟩
      · -- genG j1 vs genG j2
        rw [hG_act, hG_act, hG_act, hG_act, ← R.mul_assoc, ← R.mul_assoc, ← R.chi_add, ← R.chi_add, hvecSub_comm]
        congr 1; apply R.chi_congr
        have ht : ∀ A B C : QPhase, QPhase.EqMod1 ((A - B) + (B - C)) (A - C) := by
          intro A B C; apply QPhase.eqMod1_of_eqQ
          change ((A.num * (B.den : Int) + (-B.num) * (A.den : Int)) * ((B.den * C.den : Nat) : Int) +
                  (B.num * (C.den : Int) + (-C.num) * (B.den : Int)) * ((A.den * B.den : Nat) : Int)) * ((A.den * C.den : Nat) : Int) =
                 (A.num * (C.den : Int) + (-C.num) * (A.den : Int)) * (((A.den * B.den) * (B.den * C.den) : Nat) : Int)
          simp only [Int.natCast_mul]; grind
        exact QPhase.eqMod1_trans (ht _ _ _) (QPhase.eqMod1_symm (ht _ _ _))
      · -- genG j1 vs genP a2
        rw [hG_act, hP_act, hP_act, hG_act, R.chi_congr _ _ (hP_shift_inv a2 j1 y)]
        exact hdiag_comm _ _ _
      · -- genG j1 vs genQ b2
        rw [hG_act, hQ_act, hQ_act, hG_act, R.chi_congr _ _ (hQ_shift_inv b2 j1 y)]
        exact hdiag_comm _ _ _
      · -- genP a1 vs genG j2
        rw [hP_act, hG_act, hG_act, hP_act, R.chi_congr _ _ (hP_shift_inv a1 j2 y)]
        exact hdiag_comm _ _ _
      · rw [hP_act, hP_act, hP_act, hP_act]; exact hdiag_comm _ _ _
      · rw [hP_act, hQ_act, hQ_act, hP_act]; exact hdiag_comm _ _ _
      · -- genQ b1 vs genG j2
        rw [hQ_act, hG_act, hG_act, hQ_act, R.chi_congr _ _ (hQ_shift_inv b1 j2 y)]
        exact hdiag_comm _ _ _
      · rw [hQ_act, hP_act, hP_act, hQ_act]; exact hdiag_comm _ _ _
      · rw [hQ_act, hQ_act, hQ_act, hQ_act]; exact hdiag_comm _ _ _
    · -- (2) Stabilizes ψ_lift
      intro g hg y
      rcases hmem_gens g hg with ⟨j, rfl⟩ | ⟨a, rfl⟩ | ⟨b, rfl⟩
      · rw [hG_act]
        by_cases hy : V_aff y
        · have hy' : V_aff (vecSub hp.pos y (shiftV j)) := (hV_shift j y).mpr hy
          rw [ite_eq_left_of_eq_true _ _ (eq_true hy'), ite_eq_left_of_eq_true _ _ (eq_true hy)]
          rw [← R.chi_add]
          apply R.chi_congr
          have h1 := htotPhi_on_V y hy.1 hy.2
          have h2 := htotPhi_on_V _ hy'.1 hy'.2
          refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (QPhase.eqMod1_sub_congr h1 h2) (QPhase.eqMod1_refl _)) ?_
          exact QPhase.eqMod1_sub_add_cancel _ _
        · have hy' : ¬ V_aff (vecSub hp.pos y (shiftV j)) := fun h => hy ((hV_shift j y).mp h)
          rw [ite_eq_right_of_eq_false _ _ (eq_false hy'), ite_eq_right_of_eq_false _ _ (eq_false hy)]
          rw [R.mul_comm, R.zero_mul]
      · rw [hP_act]
        by_cases hy : V_aff y
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hy)]
          have h0 : QPhase.EqMod1 (QPhase.mkFrac (((projMid y a).val : Int) - ((matVecAffine hp.pos M c (projFirst y) a).val : Int)) p hp.pos) 0 :=
            (hdiff_zero_iff _ _ (projMid y a).isLt (matVecAffine _ _ _ _ a).isLt).mpr (congrArg Fin.val (congrFun hy.1 a))
          rw [R.chi_congr _ _ h0, R.chi_zero, R.one_mul]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hy)]
          rw [R.mul_comm, R.zero_mul]
      · rw [hQ_act]
        by_cases hy : V_aff y
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hy)]
          have h0 : QPhase.EqMod1 (QPhase.mkFrac (((projLast y b).val : Int) - ((matVecAffine hp.pos N (vecZero p r hp.pos) (projFirst y) b).val : Int)) p hp.pos) 0 :=
            (hdiff_zero_iff _ _ (projLast y b).isLt (matVecAffine _ _ _ _ b).isLt).mpr (congrArg Fin.val (congrFun hy.2 b))
          rw [R.chi_congr _ _ h0, R.chi_zero, R.one_mul]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hy)]
          rw [R.mul_comm, R.zero_mul]
    · -- (3) Uniqueness: any state ψ stabilized by all g ∈ gens is a scalar multiple of ψ_lift!
      intro ψ hstab
      have hG_fix : ∀ (j : Fin ℓ) (y : Vec p n), (genG j).act R ψ y = ψ y := fun j y =>
        hstab (genG j) (by simp [gens]) y
      have hP_fix : ∀ (a : Fin n1) (y : Vec p n), (genP a).act R ψ y = ψ y := fun a y =>
        hstab (genP a) (by simp [gens]) y
      have hQ_fix : ∀ (b : Fin r) (y : Vec p n), (genQ b).act R ψ y = ψ y := fun b y =>
        hstab (genQ b) (by simp [gens]) y
      -- Step A: ψ vanishes off V_aff!
      have hoff : ∀ y : Vec p n, ¬ V_aff y → ψ y = R.zero := by
        intro y hny
        by_cases hM : projMid y = matVecAffine hp.pos M c (projFirst y)
        · have hN : projLast y ≠ matVecAffine hp.pos N (vecZero p r hp.pos) (projFirst y) := fun h => hny ⟨hM, h⟩
          have hex : ∃ b : Fin r, (projLast y b).val ≠ (matVecAffine hp.pos N (vecZero p r hp.pos) (projFirst y) b).val := by
            by_cases hall : ∀ b : Fin r, (projLast y b).val = (matVecAffine hp.pos N (vecZero p r hp.pos) (projFirst y) b).val
            · exact absurd (funext (fun b => Fin.ext (hall b))) hN
            · exact Classical.not_forall.mp hall
          obtain ⟨b, hb⟩ := hex
          have hne0 : ¬ QPhase.EqMod1 (QPhase.mkFrac (((projLast y b).val : Int) - ((matVecAffine hp.pos N (vecZero p r hp.pos) (projFirst y) b).val : Int)) p hp.pos) 0 :=
            fun h => hb ((hdiff_zero_iff _ _ (projLast y b).isLt (matVecAffine _ _ _ _ b).isLt).mp h)
          have hfix := hQ_fix b y
          rw [hQ_act] at hfix
          exact R.phase_eig_zero _ _ hne0 hfix
        · have hex : ∃ a : Fin n1, (projMid y a).val ≠ (matVecAffine hp.pos M c (projFirst y) a).val := by
            by_cases hall : ∀ a : Fin n1, (projMid y a).val = (matVecAffine hp.pos M c (projFirst y) a).val
            · exact absurd (funext (fun a => Fin.ext (hall a))) hM
            · exact Classical.not_forall.mp hall
          obtain ⟨a, ha⟩ := hex
          have hne0 : ¬ QPhase.EqMod1 (QPhase.mkFrac (((projMid y a).val : Int) - ((matVecAffine hp.pos M c (projFirst y) a).val : Int)) p hp.pos) 0 :=
            fun h => ha ((hdiff_zero_iff _ _ (projMid y a).isLt (matVecAffine _ _ _ _ a).isLt).mp h)
          have hfix := hP_fix a y
          rw [hP_act] at hfix
          exact R.phase_eig_zero _ _ hne0 hfix
      -- Step B: On V_aff, `unphased y := χ(-totPhi y) * ψ y` is invariant under every shiftV j!
      let y0 : Vec p n := packTriple (vecZero p ℓ hp.pos) c (vecZero p r hp.pos)
      let lam : K := R.mul (R.chi (-(totPhi y0))) (ψ y0)
      have hunphased_step : ∀ (j : Fin ℓ) (y : Vec p n),
          R.mul (R.chi (-(totPhi y))) (ψ y) = R.mul (R.chi (-(totPhi (vecSub hp.pos y (shiftV j))))) (ψ (vecSub hp.pos y (shiftV j))) := by
        intro j y
        have hfix := hG_fix j y
        rw [hG_act] at hfix
        calc R.mul (R.chi (-(totPhi y))) (ψ y)
            = R.mul (R.chi (-(totPhi y))) (R.mul (R.chi (totPhi y - totPhi (vecSub hp.pos y (shiftV j)))) (ψ (vecSub hp.pos y (shiftV j)))) := by rw [← hfix]
          _ = R.mul (R.chi (-(totPhi y) + (totPhi y - totPhi (vecSub hp.pos y (shiftV j))))) (ψ (vecSub hp.pos y (shiftV j))) := by
              rw [← R.mul_assoc, ← R.chi_add]
          _ = R.mul (R.chi (-(totPhi (vecSub hp.pos y (shiftV j))))) (ψ (vecSub hp.pos y (shiftV j))) := by
              congr 1; apply R.chi_congr
              apply QPhase.eqMod1_of_eqQ
              generalize totPhi y = A, totPhi (vecSub hp.pos y (shiftV j)) = B
              change ((-A.num) * ((A.den * B.den : Nat) : Int) +
                      (A.num * (B.den : Int) + (-B.num) * (A.den : Int)) * (A.den : Int)) * (B.den : Int) =
                     (-B.num) * ((A.den * (A.den * B.den) : Nat) : Int)
              simp only [Int.natCast_mul]; grind
      -- Repeat hunphased_step `t` times along `shiftV j`!
      have hunphased_scale : ∀ (j : Fin ℓ) (t : Nat) (y : Vec p n),
          R.mul (R.chi (-(totPhi y))) (ψ y) =
          R.mul (R.chi (-(totPhi (vecSub hp.pos y (vecScale hp.pos t (shiftV j)))))) (ψ (vecSub hp.pos y (vecScale hp.pos t (shiftV j)))) := by
        intro j t
        induction t with
        | zero => intro y; rw [vecScale_zero, hvecSub_zero]
        | succ m ihm =>
          intro y
          have hsub_step : vecSub hp.pos (vecSub hp.pos y (vecScale hp.pos m (shiftV j))) (shiftV j) =
                           vecSub hp.pos y (vecScale hp.pos (m + 1) (shiftV j)) := by
            funext i; apply Fin.ext; simp only [vecSub, vecScale]
            have hy := (y i).isLt; have hv := (shiftV j i).isLt
            have h1 : (m * (shiftV j i).val) % p < p := Nat.mod_lt _ hp.pos
            -- Both sides equal ((y i) + 2*p - ((m+1)*v % p)) % p!
            -- Verify via mod_add_cancel with S = ((m+1)*v)%p!
            apply mod_add_cancel (S := ((m + 1) * (shiftV j i).val) % p) hp.pos (Nat.mod_lt _ hp.pos) (Nat.mod_lt _ hp.pos)
            rw [Nat.add_mod_mod, Nat.add_mod_mod]
            have hR : (((m + 1) * (shiftV j i).val) % p + ((y i).val + p - ((m + 1) * (shiftV j i).val) % p)) % p = (y i).val := by
              have hlt := Nat.mod_lt ((m + 1) * (shiftV j i).val) hp.pos
              have : ((m + 1) * (shiftV j i).val) % p + ((y i).val + p - ((m + 1) * (shiftV j i).val) % p) = (y i).val + p := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
            rw [hR]
            -- LHS: (((m+1)*v)%p + ((y+p-(m*v)%p)%p + p - v)) % p = y!
            have hL1 : (((m + 1) * (shiftV j i).val) % p + (((y i).val + p - (m * (shiftV j i).val) % p) % p + p - (shiftV j i).val)) % p =
                       ((m * (shiftV j i).val) % p + (shiftV j i).val + (((y i).val + p - (m * (shiftV j i).val) % p) % p + p - (shiftV j i).val)) % p := by
              rw [Nat.mod_add_mod, Nat.add_mul, Nat.one_mul, Nat.add_mod (m * (shiftV j i).val + (shiftV j i).val),
                  Nat.add_mod (m * (shiftV j i).val), Nat.add_mod ((m * (shiftV j i).val) % p + (shiftV j i).val),
                  Nat.add_mod ((m * (shiftV j i).val) % p)]
              simp
            rw [hL1]
            have hlt2 := Nat.mod_lt ((y i).val + p - (m * (shiftV j i).val) % p) hp.pos
            have hL2 : (m * (shiftV j i).val) % p + (shiftV j i).val + (((y i).val + p - (m * (shiftV j i).val) % p) % p + p - (shiftV j i).val) =
                       ((m * (shiftV j i).val) % p + ((y i).val + p - (m * (shiftV j i).val) % p) % p) + p := by omega
            rw [hL2, Nat.add_mod_right, Nat.add_mod_mod]
            have hL3 : (m * (shiftV j i).val) % p + ((y i).val + p - (m * (shiftV j i).val) % p) = (y i).val + p := by omega
            rw [hL3, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
          rw [ihm y, hunphased_step j _, hsub_step]
      -- Step C: Any y ∈ V_aff can be shifted down coordinate-by-coordinate to y0!
      have hunphased_V : ∀ y : Vec p n, V_aff y → R.mul (R.chi (-(totPhi y))) (ψ y) = lam := by
        intro y hy
        -- Induct on k = 0..ℓ: zero out first k coordinates of projFirst y using shiftV 0, ..., shiftV (k-1)!
        have hstep : ∀ (k : Nat), k ≤ ℓ →
            ∃ z : Vec p n, V_aff z ∧
              (∀ j : Fin ℓ, j.val < k → (projFirst z j).val = 0) ∧
              R.mul (R.chi (-(totPhi y))) (ψ y) = R.mul (R.chi (-(totPhi z))) (ψ z) := by
          intro k
          induction k with
          | zero => intro _; exact ⟨y, hy, fun _ hj => by omega, rfl⟩
          | succ m ihm =>
            intro hm
            obtain ⟨z, hzV, hz0, hzeq⟩ := ihm (by omega)
            let jm : Fin ℓ := ⟨m, by omega⟩
            let t := (projFirst z jm).val
            let z' := vecSub hp.pos z (vecScale hp.pos t (shiftV jm))
            have hV_scale : ∀ s (u : Vec p n), V_aff u → V_aff (vecSub hp.pos u (vecScale hp.pos s (shiftV jm))) := by
              intro s; induction s with
              | zero => intro u hu; rwa [vecScale_zero, hvecSub_zero]
              | succ r ihr =>
                intro u hu
                have hsub_s : vecSub hp.pos (vecSub hp.pos u (vecScale hp.pos r (shiftV jm))) (shiftV jm) =
                              vecSub hp.pos u (vecScale hp.pos (r + 1) (shiftV jm)) := by
                  funext i; apply Fin.ext; simp only [vecSub, vecScale]
                  have hu_lt := (u i).isLt; have hv_lt := (shiftV jm i).isLt
                  apply mod_add_cancel (S := ((r + 1) * (shiftV jm i).val) % p) hp.pos (Nat.mod_lt _ hp.pos) (Nat.mod_lt _ hp.pos)
                  rw [Nat.add_mod_mod, Nat.add_mod_mod]
                  have hlt := Nat.mod_lt ((r + 1) * (shiftV jm i).val) hp.pos
                  have hR : (((r + 1) * (shiftV jm i).val) % p + ((u i).val + p - ((r + 1) * (shiftV jm i).val) % p)) % p = (u i).val := by
                    have : ((r + 1) * (shiftV jm i).val) % p + ((u i).val + p - ((r + 1) * (shiftV jm i).val) % p) = (u i).val + p := by omega
                    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hu_lt]
                  rw [hR]
                  have hL1 : (((r + 1) * (shiftV jm i).val) % p + (((u i).val + p - (r * (shiftV jm i).val) % p) % p + p - (shiftV jm i).val)) % p =
                             ((r * (shiftV jm i).val) % p + (shiftV jm i).val + (((u i).val + p - (r * (shiftV jm i).val) % p) % p + p - (shiftV jm i).val)) % p := by
                    rw [Nat.mod_add_mod, Nat.add_mul, Nat.one_mul, Nat.add_mod (r * (shiftV jm i).val + (shiftV jm i).val),
                        Nat.add_mod (r * (shiftV jm i).val), Nat.add_mod ((r * (shiftV jm i).val) % p + (shiftV jm i).val),
                        Nat.add_mod ((r * (shiftV jm i).val) % p)]
                    simp
                  rw [hL1]
                  have hlt1 := Nat.mod_lt (r * (shiftV jm i).val) hp.pos
                  have hlt2 := Nat.mod_lt ((u i).val + p - (r * (shiftV jm i).val) % p) hp.pos
                  have hL2 : (r * (shiftV jm i).val) % p + (shiftV jm i).val + (((u i).val + p - (r * (shiftV jm i).val) % p) % p + p - (shiftV jm i).val) =
                             ((r * (shiftV jm i).val) % p + ((u i).val + p - (r * (shiftV jm i).val) % p) % p) + p := by omega
                  rw [hL2, Nat.add_mod_right, Nat.add_mod_mod]
                  have hL3 : (r * (shiftV jm i).val) % p + ((u i).val + p - (r * (shiftV jm i).val) % p) = (u i).val + p := by omega
                  rw [hL3, Nat.add_mod_right, Nat.mod_eq_of_lt hu_lt]
                rw [← hsub_s]
                exact (hV_shift jm _).mpr (ihr u hu)
            refine ⟨z', hV_scale t z hzV, ?_, hzeq.trans (hunphased_scale jm t z)⟩
            intro j hj
            by_cases hjm : j.val = m
            · have hfin : j = jm := Fin.ext hjm
              rw [hfin]
              simp only [z', projFirst, vecSub, vecScale, shiftV, packTriple, jm, show m < ℓ by omega,
                         ↓reduceDIte, vecBasis, ↓reduceIte]
              have hp2 := hp.1
              rw [Nat.mod_eq_of_lt (show 1 < p by omega), Nat.mul_one, Nat.mod_eq_of_lt (projFirst z ⟨m, by omega⟩).isLt]
              change ((projFirst z ⟨m, by omega⟩).val + p - (projFirst z ⟨m, by omega⟩).val) % p = 0
              have : (projFirst z ⟨m, by omega⟩).val + p - (projFirst z ⟨m, by omega⟩).val = p := by omega
              rw [this, Nat.mod_self]
            · have hltm : j.val < m := by omega
              have hne : j ≠ jm := fun h => hjm (congrArg Fin.val h)
              have hzj0 := hz0 j hltm
              simp only [z', projFirst, vecSub, vecScale, shiftV, packTriple, j.isLt, ↓reduceDIte,
                         vecBasis, hne, ↓reduceIte, Nat.mul_zero, Nat.zero_mod, Nat.sub_zero]
              change ((projFirst z j).val + p) % p = 0
              rw [hzj0, Nat.zero_add, Nat.mod_self]
        obtain ⟨z, hzV, hz0, hzeq⟩ := hstep ℓ (Nat.le_refl ℓ)
        -- Since projFirst z = 0 and V_aff z, z MUST equal y0!
        have hz_eq_y0 : z = y0 := by
          have hz1 : projFirst z = vecZero p ℓ hp.pos := by
            funext j; apply Fin.ext; exact hz0 j j.isLt
          have hdot0 : ∀ w : Vec p ℓ, vecDot hp.pos w (vecZero p ℓ hp.pos) = ⟨0, hp.pos⟩ := by
            intro w; apply Fin.ext; simp only [vecDot, vecZero]
            have h0 : ∀ m, sumNat m (fun i => if h : i < ℓ then (w ⟨i, h⟩).val * 0 else 0) = 0 := by
              intro m; induction m with
              | zero => rfl
              | succ k ih =>
                change sumNat k _ + (if h : k < ℓ then (w ⟨k, h⟩).val * 0 else 0) = 0
                rw [ih]; by_cases hk : k < ℓ <;> simp [hk]
            rw [h0 ℓ, Nat.zero_mod]
          funext i
          by_cases h1 : i.val < ℓ
          · have := congrFun hz1 ⟨i.val, h1⟩
            simp only [y0, packTriple, h1, ↓reduceDIte]
            exact this
          · by_cases h2 : i.val < ℓ + n1
            · have hM := congrFun hzV.1 ⟨i.val - ℓ, by omega⟩
              rw [hz1] at hM
              simp only [y0, packTriple, h1, h2, ↓reduceDIte]
              have hfin : (⟨ℓ + (i.val - ℓ), by omega⟩ : Fin n) = i :=
                Fin.ext (show ℓ + (i.val - ℓ) = i.val by omega)
              simp only [projMid, hfin, matVecAffine, hdot0, Nat.zero_add] at hM
              rw [hM]; apply Fin.ext; exact Nat.mod_eq_of_lt (c _).isLt
            · have hN := congrFun hzV.2 ⟨i.val - (ℓ + n1), by omega⟩
              rw [hz1] at hN
              simp only [y0, packTriple, h1, h2, ↓reduceDIte]
              have hfin : (⟨ℓ + n1 + (i.val - (ℓ + n1)), by omega⟩ : Fin n) = i :=
                Fin.ext (show ℓ + n1 + (i.val - (ℓ + n1)) = i.val by omega)
              simp only [projLast, hfin, matVecAffine, hdot0, vecZero, Nat.add_zero] at hN
              rw [hN]; apply Fin.ext; exact Nat.zero_mod p
        rw [hz_eq_y0] at hzeq
        exact hzeq
      -- Conclude ψ y = lam * ψ_lift y for ALL y : Vec p n!
      refine ⟨lam, fun y => ?_⟩
      by_cases hy : V_aff y
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hy)]
        have hu := hunphased_V y hy
        -- Multiply hu by χ(totPhi y) = χ(φ(projFirst y))!
        have hphi_eq : R.chi (totPhi y) = R.chi (φ (projFirst y)) :=
          R.chi_congr _ _ (htotPhi_on_V y hy.1 hy.2)
        calc ψ y = R.mul R.one (ψ y) := (R.one_mul _).symm
          _ = R.mul (R.chi 0) (ψ y) := by rw [R.chi_zero]
          _ = R.mul (R.chi (totPhi y + -(totPhi y))) (ψ y) := by
              congr 1; apply R.chi_congr; exact QPhase.eqMod1_symm (QPhase.eqMod1_sub_self (totPhi y))
          _ = R.mul (R.chi (totPhi y)) (R.mul (R.chi (-(totPhi y))) (ψ y)) := by
              rw [R.chi_add, R.mul_assoc]
          _ = R.mul (R.chi (φ (projFirst y))) lam := by rw [hphi_eq, hu]
          _ = R.mul lam (R.chi (φ (projFirst y))) := R.mul_comm _ _
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hy)]
        rw [hoff y hy, R.mul_comm, R.zero_mul]

end CliffordRadon
