module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import CliffordRadon.RadonUniversality

/-!
# Theorem 3: Exact Ancilla Complexity & Modulo-3 Arithmetic Phase Transition (`CliffordRadon/AncillaSeparation.lean`)

Machine-checked proof of the **exact ancilla-complexity separation** between abelian (Eq. 119)
and non-abelian on-site Clifford-hierarchy stabilizers (`𝒢^{(k), n}`):

1. **Theorem 3a (`qubit_ccz_wh_parity`)**:
   For `p = 2` and **every** `ℓ ≥ 2`, in ANY affine-free Eq. (119) decomposition
   `C^{ℓ-1} Z(x) ≡ c_0 + ∑_{w ∈ 𝔽_2^ℓ \ {0}} f_w(w · x) (mod 1)` with `f_w ∈ 𝒞_d^{(ℓ), 1}`,
   EVERY single nonzero direction `u ∈ 𝔽_2^ℓ \ {0}` satisfies
   `2^{ℓ-1} · (f_u(1) - f_u(0)) ≡ 1/2 (mod 1)` and `f_u(1) ≢ f_u(0) (mod 1)`.
   Hence ALL `2^ℓ - 1` projective directions are mandatory (`r_{ab}(C^{ℓ-1} Z) = 2^ℓ - 1 - ℓ`)!

2. **Theorem 3b (`nonabelian_ccz_6qudit`)**:
   For **every prime `p`**, `CCZ_p = D[x_0 x_1 x_2 / p]` is uniquely stabilized on **`n = 6` qudits
   (`r_{nonab} = 3` ancillas)** by 6 explicit on-site level-2 generators `{g_0, g_1, g_2, P_0, P_1, P_2} ⊆ 𝒢^{(2), 6}`,
   and `g_0, g_1` genuinely fail to commute on the full `p^6`-dimensional Hilbert space!

3. **Theorem 3c (`ccz_mod3_dft_collapse`)**:
   For **every prime `p ≡ 1 (mod 3)`**, there exists a primitive cube root of unity `ω ∈ 𝔽_p`
   (`ω² + ω + 1 ≡ 0 (mod p)`), yielding an explicit **3-ancilla (`r = 3`, `n = 6`)** level-3 Eq. (119)
   decomposition of `CCZ_p` via the DFT-3 identity!

4. **Theorem 3d (`ccz_mod3_obstruction`)**:
   For **`p = 3`** and **every prime `p ≡ 2 (mod 3)`**, NO 3-ancilla level-3 Eq. (119) decomposition
   of `CCZ_p` exists: `r_{ab}(CCZ_p) ≥ 4 > 3 = r_{nonab}(CCZ_p)`!
-/

@[expose] public section

namespace CliffordRadon

/-! ## 1. Theorem 3a: Qubit Walsh–Hadamard Parity & Exactness of `r = 2^ℓ - 1 - ℓ` -/

/-- Prime proof for `p = 2`. -/
theorem isPrime_two : IsPrime 2 :=
  ⟨by omega, fun d hdvd => by
    have hle := Nat.le_of_dvd (by omega) hdvd
    have hpos : d ≥ 1 := Nat.pos_of_dvd_of_pos hdvd (by omega)
    omega⟩

/-- Helper: `zsmul c 0 ≡ 0 (mod 1)`. -/
theorem eqMod1_zsmul_zero_as (c : Int) : QPhase.EqMod1 (QPhase.zsmul c 0) 0 :=
  QPhase.eqMod1_of_eqQ (by unfold QPhase.zsmul QPhase.EqQ; change (c * 0) * (1 : Int) = 0 * (1 : Int); simp)

theorem finRange_three : List.finRange 3 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] := by decide

theorem finRange_six : List.finRange 6 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩] := by decide

theorem mul3_mod_aux (p a b c : Nat) : ((a % p) * (b % p) * (c % p)) % p = (a * b * c) % p := by
  rw [Nat.mul_mod, Nat.mod_mod c p, ← Nat.mul_mod a b, ← Nat.mul_mod (a * b) c]

theorem getLast_append_one_aux {α : Type} (l : List α) (x : α) (hne : l ++ [x] ≠ []) :
    (l ++ [x]).getLast hne = x := by
  induction l with
  | nil => rfl
  | cons _ tl ih =>
    have htl : tl ++ [x] ≠ [] := by intro h; have := congrArg List.length h; simp at this
    simp [List.getLast_cons htl, ih htl]

/-- Multi-controlled-Z phase on `ℓ` qubits (`p = 2`): `φ(x) = 1/2` if `x = (1,...,1)` else `0`. -/
def cczQubitPhase (ℓ : Nat) (x : Vec 2 ℓ) : QPhase :=
  if ∀ i : Fin ℓ, (x i).val = 1 then QPhase.mkFrac 1 2 (by omega) else 0

/-- For `p = 2`, any single-qubit phase `f ∈ 𝒞_d^{(L), 1}` has `2^L · (f(1) - f(0)) ≡ 0 (mod 1)`. -/
theorem qubit_single_site_dyadic (L : Nat) (f : Vec 2 1 → QPhase)
    (hf : InDiagClifford 2 1 (by omega) L f) :
    QPhase.EqMod1 (QPhase.nsmul (2 ^ L) (f (fun _ => ⟨1, by omega⟩) - f (fun _ => ⟨0, by omega⟩))) 0 := by
  induction L generalizing f with
  | zero =>
    simp only [Nat.pow_zero]
    have hsub0 : QPhase.EqMod1 (f (fun _ => ⟨1, by omega⟩) - f (fun _ => ⟨0, by omega⟩)) 0 :=
      (QPhase.eqMod1_sub_zero_iff _ _).mpr (hf (fun _ => ⟨1, by omega⟩) (fun _ => ⟨0, by omega⟩))
    refine QPhase.eqMod1_trans ?_ hsub0
    apply QPhase.eqMod1_of_eqQ; unfold QPhase.nsmul QPhase.zsmul QPhase.EqQ; grind
  | succ k ih =>
    have hdrop := p_mul_level_drop isPrime_two (show 2 - 1 ≤ k + 1 by omega) hf
    have hsub : (k + 1) - (2 - 1) = k := by omega
    rw [hsub] at hdrop
    have hih := ih (fun u => QPhase.nsmul 2 (f u)) hdrop
    have hrew : QPhase.EqMod1
        (QPhase.nsmul (2 ^ (k + 1)) (f (fun _ => ⟨1, by omega⟩) - f (fun _ => ⟨0, by omega⟩)))
        (QPhase.nsmul (2 ^ k) (QPhase.nsmul 2 (f (fun _ => ⟨1, by omega⟩)) - QPhase.nsmul 2 (f (fun _ => ⟨0, by omega⟩)))) := by
      have h1 : QPhase.EqMod1
          (QPhase.nsmul (2 ^ (k + 1)) (f (fun _ => ⟨1, by omega⟩) - f (fun _ => ⟨0, by omega⟩)))
          (QPhase.nsmul (2 ^ k) (QPhase.nsmul 2 (f (fun _ => ⟨1, by omega⟩) - f (fun _ => ⟨0, by omega⟩)))) := by
        rw [Nat.pow_succ]
        apply QPhase.eqMod1_of_eqQ; unfold QPhase.nsmul QPhase.zsmul QPhase.EqQ
        simp only [Int.natCast_mul]; grind
      exact QPhase.eqMod1_trans h1 (QPhase.eqMod1_zsmul_congr _ (QPhase.eqMod1_zsmul_sub 2 _ _))
    exact QPhase.eqMod1_trans hrew hih

/-- Binary sign `(-1)^(u · x) ∈ {+1, -1}` as an `Int`. -/
def walshSign {ℓ : Nat} (u x : Vec 2 ℓ) : Int :=
  if (vecDot (by omega) u x).val = 0 then 1 else -1

/-- Binary Walsh orthogonality: `∑_{x ∈ 𝔽_2^ℓ} (-1)^{v · x} = (if v = 0 then 2^ℓ else 0)`. -/
theorem walsh_sum_int (ℓ : Nat) (v : Vec 2 ℓ) :
    ((allVecs 2 ℓ).foldr (fun x acc => walshSign v x + acc) 0) =
    if v = vecZero 2 ℓ (by omega) then ((2 ^ ℓ : Nat) : Int) else 0 := by
  have hsum_eq : ∀ (xs : List (Vec 2 ℓ)),
      xs.foldr (fun x acc => walshSign v x + acc) 0 =
      ((xs.filter (fun x => decide ((vecDot (by omega) v x).val = 0))).length : Int) -
      ((xs.filter (fun x => !decide ((vecDot (by omega) v x).val = 0))).length : Int) := by
    intro xs; induction xs with
    | nil => simp
    | cons a tl ih =>
      rw [List.foldr_cons, ih]
      simp only [List.filter_cons]
      unfold walshSign
      by_cases h0 : (vecDot (by omega) v a).val = 0
      · have hd : decide ((vecDot (by omega) v a).val = 0) = true := decide_eq_true h0
        rw [ite_eq_left_of_eq_true _ _ (eq_true h0), hd]
        simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.length_cons]; omega
      · have hd : decide ((vecDot (by omega) v a).val = 0) = false := decide_eq_false h0
        rw [ite_eq_right_of_eq_false _ _ (eq_false h0), hd]
        simp only [↓reduceIte, Bool.not_false, Bool.false_eq_true, List.length_cons]; omega
  rw [hsum_eq (allVecs 2 ℓ)]
  have htot := length_filter_add_not_aux (allVecs 2 ℓ) (fun x => decide ((vecDot (by omega) v x).val = 0))
  rw [length_allVecs] at htot
  by_cases hv0 : v = vecZero 2 ℓ (by omega)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hv0)]
    have hall : (allVecs 2 ℓ).filter (fun x => decide ((vecDot (by omega) v x).val = 0)) = allVecs 2 ℓ := by
      rw [List.filter_eq_self]
      intro x _; rw [hv0]; apply decide_eq_true
      have hz : ∀ m, sumNat m (fun i => if h : i < ℓ then 0 * (x ⟨i, h⟩).val else 0) = 0 := by
        intro m; induction m with
        | zero => rfl
        | succ k ihk =>
          change sumNat k _ + (if h : k < ℓ then 0 * (x ⟨k, h⟩).val else 0) = 0
          rw [ihk]; by_cases hk : k < ℓ <;> simp [hk]
      change (sumNat ℓ (fun i => if h : i < ℓ then 0 * (x ⟨i, h⟩).val else 0)) % 2 = 0
      rw [hz ℓ]
    rw [hall, length_allVecs] at htot ⊢; omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hv0)]
    have hℓ1 : ℓ ≥ 1 := by
      by_cases h0 : ℓ = 0
      · exfalso; apply hv0; subst h0; funext i; exact Fin.elim0 i
      · omega
    have hfnz : firstNonzero v ≠ none := fun h => hv0 ((firstNonzero_none_iff (by omega) v).mp h)
    cases hfn : firstNonzero v with
    | none => exact absurd hfn hfnz
    | some j0 =>
      have hj0 := (firstNonzeroFrom_some_spec v 0 j0 hfn).2.1
      have hcnt := count_allVecs_ortho_nonzero isPrime_two hℓ1 v j0 hj0
      have hfilt_eq : (allVecs 2 ℓ).filter (fun x => decide ((vecDot (by omega) v x).val = 0)) =
                      (allVecs 2 ℓ).filter (fun x => decide (vecDot (by omega) x v = ⟨0, by omega⟩)) := by
        congr 1; funext x; rw [vecDot_comm]
        by_cases h0 : (vecDot (by omega) v x).val = 0
        · have hfin : vecDot (by omega) v x = ⟨0, by omega⟩ := Fin.ext h0; simp
        · have hne : vecDot (by omega) v x ≠ ⟨0, by omega⟩ := fun h => h0 (congrArg Fin.val h); simp
      rw [hfilt_eq, hcnt] at htot ⊢
      have hpow : 2 ^ ℓ = 2 ^ (ℓ - 1) + 2 ^ (ℓ - 1) := by
        have hℓe : ℓ = (ℓ - 1) + 1 := by omega
        have : 2 ^ ((ℓ - 1) + 1) = 2 ^ (ℓ - 1) * 2 := Nat.pow_succ 2 (ℓ - 1)
        rw [← hℓe] at this; omega
      omega

theorem eqMod1_sumList_zsmul_const {α : Type} (xs : List α) (c : α → Int) (q : QPhase) :
    QPhase.EqMod1 (QPhase.sumList xs (fun x => QPhase.zsmul (c x) q))
                  (QPhase.zsmul (xs.foldr (fun x acc => c x + acc) 0) q) := by
  induction xs with
  | nil =>
    simp only [QPhase.sumList, List.foldr_nil]
    apply QPhase.eqMod1_of_eqQ; unfold QPhase.zsmul QPhase.EqQ
    change (0 : Int) * (q.den : Int) = ((0 : Int) * q.num) * 1; simp
  | cons a tl ih =>
    simp only [QPhase.sumList, List.foldr_cons]
    exact QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (QPhase.eqMod1_refl _) ih)
      (QPhase.eqMod1_symm (QPhase.eqMod1_add_zsmul _ _ _))

/--
**Theorem 3a (Qubit Walsh–Hadamard Parity & Exactness of `r = 2^ℓ - 1 - ℓ`)**:
For every `ℓ ≥ 2`, in ANY Eq. (119) decomposition of `C^{ℓ-1} Z` over `𝔽_2^ℓ \ {0}` with
single-qubit level-`ℓ` gates `f : Vec 2 ℓ → Vec 2 1 → QPhase`, EVERY nonzero direction `u ∈ projDirs 2 ℓ`
has `2^{ℓ-1} · (f u 1 - f u 0) ≡ 1/2 (mod 1)` and `f u 1 ≢ f u 0 (mod 1)`!
-/
theorem qubit_ccz_wh_parity (ℓ : Nat) (hℓ : ℓ ≥ 2)
    (c0 : QPhase) (f : Vec 2 ℓ → Vec 2 1 → QPhase)
    (_hf_lvl : ∀ w ∈ projDirs 2 ℓ, InDiagClifford 2 1 (by omega) ℓ (f w))
    (hdecomp : ∀ x : Vec 2 ℓ,
      QPhase.EqMod1 (cczQubitPhase ℓ x)
        (c0 + QPhase.sumList (projDirs 2 ℓ) (fun w => f w (fun _ => vecDot (by omega) w x)))) :
    ∀ u ∈ projDirs 2 ℓ,
      QPhase.EqMod1 (QPhase.nsmul (2 ^ (ℓ - 1)) (f u (fun _ => ⟨1, by omega⟩) - f u (fun _ => ⟨0, by omega⟩)))
                    (QPhase.mkFrac 1 2 (by omega)) ∧
      ¬ QPhase.EqMod1 (f u (fun _ => ⟨1, by omega⟩)) (f u (fun _ => ⟨0, by omega⟩)) := by
  intro u hu
  have hu_nz : u ≠ vecZero 2 ℓ (by omega) := by
    intro h0; simp only [projDirs, List.mem_filter] at hu
    have hpd := hu.2; unfold isProjDir at hpd
    rw [(firstNonzero_none_iff (by omega) u).mpr h0] at hpd; cases hpd
  have hW_eq : QPhase.EqMod1
      (QPhase.sumList (allVecs 2 ℓ) (fun x => QPhase.zsmul (walshSign u x) (cczQubitPhase ℓ x)))
      (QPhase.sumList (allVecs 2 ℓ) (fun x => QPhase.zsmul (walshSign u x)
        (c0 + QPhase.sumList (projDirs 2 ℓ) (fun w => f w (fun _ => vecDot (by omega) w x))))) :=
    QPhase.eqMod1_sumList_congr (fun x _ => QPhase.eqMod1_zsmul_congr (walshSign u x) (hdecomp x))
  let allOnes : Vec 2 ℓ := fun _ => ⟨1, by omega⟩
  have hLHS : QPhase.EqMod1
      (QPhase.sumList (allVecs 2 ℓ) (fun x => QPhase.zsmul (walshSign u x) (cczQubitPhase ℓ x)))
      (QPhase.mkFrac 1 2 (by omega)) := by
    have hsingle : ∀ (xs : List (Vec 2 ℓ)), xs.Nodup →
        (allOnes ∈ xs → QPhase.EqMod1 (QPhase.sumList xs (fun x => QPhase.zsmul (walshSign u x) (cczQubitPhase ℓ x)))
          (QPhase.zsmul (walshSign u allOnes) (QPhase.mkFrac 1 2 (by omega)))) ∧
        (allOnes ∉ xs → QPhase.EqMod1 (QPhase.sumList xs (fun x => QPhase.zsmul (walshSign u x) (cczQubitPhase ℓ x))) 0) := by
      intro xs; induction xs with
      | nil => intro _; exact ⟨fun h => (by cases h), fun _ => QPhase.eqMod1_refl 0⟩
      | cons a tl ih =>
        intro hnd
        have ha_not : a ∉ tl := (List.nodup_cons.mp hnd).1
        have htl_nd : tl.Nodup := (List.nodup_cons.mp hnd).2
        have hih := ih htl_nd
        have hzero_of_ne : ∀ x : Vec 2 ℓ, x ≠ allOnes →
            QPhase.EqMod1 (QPhase.zsmul (walshSign u x) (cczQubitPhase ℓ x)) 0 := by
          intro x hne; unfold cczQubitPhase
          have hnot : ¬(∀ i : Fin ℓ, (x i).val = 1) := by
            intro hall; apply hne; funext i; apply Fin.ext; exact hall i
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
          exact eqMod1_zsmul_zero_as _
        constructor
        · intro hmem; simp only [QPhase.sumList]
          by_cases ha1 : a = allOnes
          · subst ha1
            have hall : ∀ i : Fin ℓ, (allOnes i).val = 1 := fun _ => rfl
            unfold cczQubitPhase; rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
            exact QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (QPhase.eqMod1_refl _) (hih.2 ha_not))
              (QPhase.eqMod1_add_zero _)
          · have hin_tl : allOnes ∈ tl := by
              cases hmem with
              | head => exact absurd rfl ha1
              | tail _ ht => exact ht
            exact QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (hzero_of_ne a ha1) (hih.1 hin_tl))
              (QPhase.eqMod1_zero_add _)
        · intro hnot; simp only [QPhase.sumList]
          have ha1 : a ≠ allOnes := fun h => hnot (h ▸ List.Mem.head _)
          have hnt : allOnes ∉ tl := fun h => hnot (List.Mem.tail _ h)
          exact QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (hzero_of_ne a ha1) (hih.2 hnt))
            (QPhase.eqMod1_add_zero 0)
    refine QPhase.eqMod1_trans ((hsingle (allVecs 2 ℓ) (nodup_allVecs 2 ℓ)).1 (mem_allVecs allOnes)) ?_
    unfold walshSign
    by_cases h0 : (vecDot (by omega) u allOnes).val = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
      apply QPhase.eqMod1_of_eqQ; unfold QPhase.zsmul QPhase.EqQ; grind
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
      refine ⟨-1, ?_⟩
      change ((-1 : Int) * 1) * (2 : Int) - 1 * (2 : Int) = (-1 : Int) * ((2 : Int) * (2 : Int)); omega
  have hRHS_c0 : QPhase.EqMod1 (QPhase.sumList (allVecs 2 ℓ) (fun x => QPhase.zsmul (walshSign u x) c0)) 0 := by
    refine QPhase.eqMod1_trans (eqMod1_sumList_zsmul_const (allVecs 2 ℓ) (fun x => walshSign u x) c0) ?_
    rw [walsh_sum_int ℓ u, ite_eq_right_of_eq_false _ _ (eq_false hu_nz)]
    apply QPhase.eqMod1_of_eqQ; unfold QPhase.zsmul QPhase.EqQ
    change (0 * c0.num) * (1 : Int) = 0 * (c0.den : Int); simp
  have hinner_w : ∀ w ∈ projDirs 2 ℓ,
      QPhase.EqMod1
        (QPhase.sumList (allVecs 2 ℓ) (fun x => QPhase.zsmul (walshSign u x) (f w (fun _ => vecDot (by omega) w x))))
        (if w = u then QPhase.zsmul (-((2 ^ (ℓ - 1) : Nat) : Int)) (f w (fun _ => ⟨1, by omega⟩) - f w (fun _ => ⟨0, by omega⟩)) else 0) := by
    intro w _
    let Δw := f w (fun _ => ⟨1, by omega⟩) - f w (fun _ => ⟨0, by omega⟩)
    have hfw_split : ∀ x ∈ allVecs 2 ℓ,
        QPhase.EqMod1 (QPhase.zsmul (walshSign u x) (f w (fun _ => vecDot (by omega) w x)))
          (QPhase.zsmul (walshSign u x) (f w (fun _ => ⟨0, by omega⟩)) +
           QPhase.zsmul (walshSign u x * ((vecDot (by omega) w x).val : Int)) Δw) := by
      intro x _
      have hbit : QPhase.EqMod1 (f w (fun _ => vecDot (by omega) w x))
          (f w (fun _ => ⟨0, by omega⟩) + QPhase.zsmul ((vecDot (by omega) w x).val : Int) Δw) := by
        have hlt := (vecDot (by omega) w x).isLt
        by_cases h0 : (vecDot (by omega) w x).val = 0
        · have hfin : (fun _ : Fin 1 => vecDot (by omega) w x) = (fun _ : Fin 1 => ⟨0, by omega⟩) :=
            funext (fun _ => Fin.ext h0)
          rw [hfin, h0]
          have hz : QPhase.EqMod1 (QPhase.zsmul ((0 : Nat) : Int) Δw) 0 := by
            apply QPhase.eqMod1_of_eqQ; unfold QPhase.zsmul QPhase.EqQ
            change ((0 : Int) * Δw.num) * 1 = 0 * (Δw.den : Int); simp
          exact QPhase.eqMod1_symm (QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (QPhase.eqMod1_refl _) hz) (QPhase.eqMod1_add_zero _))
        · have h1 : (vecDot (by omega) w x).val = 1 := by omega
          have hfin : (fun _ : Fin 1 => vecDot (by omega) w x) = (fun _ : Fin 1 => ⟨1, by omega⟩) :=
            funext (fun _ => Fin.ext h1)
          rw [hfin, h1]
          have h1d : QPhase.EqMod1 (QPhase.zsmul ((1 : Nat) : Int) Δw) Δw := by
            apply QPhase.eqMod1_of_eqQ; unfold QPhase.zsmul QPhase.EqQ; grind
          exact QPhase.eqMod1_symm (QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (QPhase.eqMod1_refl _) h1d)
            (QPhase.eqMod1_trans (QPhase.eqMod1_add_comm _ _) (QPhase.eqMod1_sub_add_cancel _ _)))
      refine QPhase.eqMod1_trans (QPhase.eqMod1_zsmul_congr (walshSign u x) hbit) ?_
      refine QPhase.eqMod1_trans (QPhase.eqMod1_zsmul_add _ _ _) ?_
      apply QPhase.eqMod1_add_congr (QPhase.eqMod1_refl _)
      apply QPhase.eqMod1_of_eqQ; unfold QPhase.zsmul QPhase.EqQ; grind
    refine QPhase.eqMod1_trans (QPhase.eqMod1_sumList_congr hfw_split) ?_
    refine QPhase.eqMod1_trans (QPhase.eqMod1_sumList_add (allVecs 2 ℓ) _ _) ?_
    have hfirst0 : QPhase.EqMod1 (QPhase.sumList (allVecs 2 ℓ) (fun x => QPhase.zsmul (walshSign u x) (f w (fun _ => ⟨0, by omega⟩)))) 0 := by
      refine QPhase.eqMod1_trans (eqMod1_sumList_zsmul_const (allVecs 2 ℓ) (fun x => walshSign u x) _) ?_
      rw [walsh_sum_int ℓ u, ite_eq_right_of_eq_false _ _ (eq_false hu_nz)]
      apply QPhase.eqMod1_of_eqQ; unfold QPhase.zsmul QPhase.EqQ
      change (0 * (f w (fun _ => ⟨0, by omega⟩)).num) * 1 = 0 * ((f w (fun _ => ⟨0, by omega⟩)).den : Int); simp
    refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr hfirst0 (eqMod1_sumList_zsmul_const (allVecs 2 ℓ) _ Δw)) ?_
    refine QPhase.eqMod1_trans (QPhase.eqMod1_zero_add _) ?_
    have hcoeff : (allVecs 2 ℓ).foldr (fun x acc => walshSign u x * ((vecDot (by omega) w x).val : Int) + acc) 0 =
        if w = u then -((2 ^ (ℓ - 1) : Nat) : Int) else 0 := by
      have h2 : ∀ (xs : List (Vec 2 ℓ)),
          2 * (xs.foldr (fun x acc => walshSign u x * ((vecDot (by omega) w x).val : Int) + acc) 0) =
          xs.foldr (fun x acc => walshSign u x + acc) 0 -
          xs.foldr (fun x acc => walshSign (vecAdd (by omega) u w) x + acc) 0 := by
        intro xs; induction xs with
        | nil => simp
        | cons a tl ih =>
          simp only [List.foldr_cons]
          have hpt : 2 * (walshSign u a * ((vecDot (by omega) w a).val : Int)) =
                     walshSign u a - walshSign (vecAdd (by omega) u w) a := by
            have hdot : (vecDot (by omega) (vecAdd (by omega) u w) a).val =
                        ((vecDot (by omega) u a).val + (vecDot (by omega) w a).val) % 2 := by
              rw [vecDot_comm (by omega) (vecAdd (by omega) u w) a, vecDot_add_right,
                  vecDot_comm (by omega) a u, vecDot_comm (by omega) a w]
            have hu_lt := (vecDot (by omega) u a).isLt
            have hw_lt := (vecDot (by omega) w a).isLt
            unfold walshSign; rw [hdot]
            have hu2 : (vecDot (by omega) u a).val = 0 ∨ (vecDot (by omega) u a).val = 1 := by omega
            have hw2 : (vecDot (by omega) w a).val = 0 ∨ (vecDot (by omega) w a).val = 1 := by omega
            rcases hu2 with hu0 | hu1 <;> rcases hw2 with hw0 | hw1 <;> simp [*]
          omega
      have hfull := h2 (allVecs 2 ℓ)
      rw [walsh_sum_int ℓ u, walsh_sum_int ℓ (vecAdd (by omega) u w),
          ite_eq_right_of_eq_false _ _ (eq_false hu_nz)] at hfull
      have hadd0_iff : vecAdd (by omega) u w = vecZero 2 ℓ (by omega) ↔ w = u := by
        constructor
        · intro h; funext i; apply Fin.ext
          have hi := congrArg Fin.val (congrFun h i)
          simp only [vecAdd, vecZero] at hi
          have hu' := (u i).isLt; have hw' := (w i).isLt; omega
        · intro h; subst h; funext i; apply Fin.ext
          simp only [vecAdd, vecZero]; have := (w i).isLt; omega
      have hpow : 2 ^ ℓ = 2 * 2 ^ (ℓ - 1) := by
        have hℓe : ℓ = (ℓ - 1) + 1 := by omega
        have : 2 ^ ((ℓ - 1) + 1) = 2 ^ (ℓ - 1) * 2 := Nat.pow_succ 2 (ℓ - 1)
        rw [← hℓe] at this; omega
      by_cases hwu : w = u
      · have h0 := hadd0_iff.mpr hwu
        rw [ite_eq_left_of_eq_true _ _ (eq_true h0)] at hfull
        rw [ite_eq_left_of_eq_true _ _ (eq_true hwu)]; omega
      · have h0 : vecAdd (by omega) u w ≠ vecZero 2 ℓ (by omega) := fun h => hwu (hadd0_iff.mp h)
        rw [ite_eq_right_of_eq_false _ _ (eq_false h0)] at hfull
        rw [ite_eq_right_of_eq_false _ _ (eq_false hwu)]; omega
    rw [hcoeff]
    by_cases hwu : w = u
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hwu), ite_eq_left_of_eq_true _ _ (eq_true hwu)]
      exact QPhase.eqMod1_refl _
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hwu), ite_eq_right_of_eq_false _ _ (eq_false hwu)]
      apply QPhase.eqMod1_of_eqQ; unfold QPhase.zsmul QPhase.EqQ
      change (0 * Δw.num) * 1 = 0 * (Δw.den : Int); simp
  have hRHS : QPhase.EqMod1
      (QPhase.sumList (allVecs 2 ℓ) (fun x => QPhase.zsmul (walshSign u x)
        (c0 + QPhase.sumList (projDirs 2 ℓ) (fun w => f w (fun _ => vecDot (by omega) w x)))))
      (QPhase.zsmul (-((2 ^ (ℓ - 1) : Nat) : Int)) (f u (fun _ => ⟨1, by omega⟩) - f u (fun _ => ⟨0, by omega⟩))) := by
    have hsplit : ∀ x ∈ allVecs 2 ℓ,
        QPhase.EqMod1
          (QPhase.zsmul (walshSign u x) (c0 + QPhase.sumList (projDirs 2 ℓ) (fun w => f w (fun _ => vecDot (by omega) w x))))
          (QPhase.zsmul (walshSign u x) c0 +
           QPhase.sumList (projDirs 2 ℓ) (fun w => QPhase.zsmul (walshSign u x) (f w (fun _ => vecDot (by omega) w x)))) := by
      intro x _
      exact QPhase.eqMod1_trans (QPhase.eqMod1_zsmul_add _ _ _)
        (QPhase.eqMod1_add_congr (QPhase.eqMod1_refl _) (QPhase.eqMod1_symm (QPhase.eqMod1_sumList_zsmul (projDirs 2 ℓ) _ _)))
    refine QPhase.eqMod1_trans (QPhase.eqMod1_sumList_congr hsplit) ?_
    refine QPhase.eqMod1_trans (QPhase.eqMod1_sumList_add (allVecs 2 ℓ) _ _) ?_
    refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr hRHS_c0
      (QPhase.eqMod1_sumList_comm (allVecs 2 ℓ) (projDirs 2 ℓ) _)) ?_
    refine QPhase.eqMod1_trans (QPhase.eqMod1_zero_add _) ?_
    refine QPhase.eqMod1_trans (QPhase.eqMod1_sumList_congr hinner_w) ?_
    have hcol : ∀ (xs : List (Vec 2 ℓ)), xs.Nodup →
        (u ∈ xs → QPhase.EqMod1 (QPhase.sumList xs (fun w => if w = u then QPhase.zsmul (-((2 ^ (ℓ - 1) : Nat) : Int)) (f w (fun _ => ⟨1, by omega⟩) - f w (fun _ => ⟨0, by omega⟩)) else 0))
          (QPhase.zsmul (-((2 ^ (ℓ - 1) : Nat) : Int)) (f u (fun _ => ⟨1, by omega⟩) - f u (fun _ => ⟨0, by omega⟩)))) ∧
        (u ∉ xs → QPhase.EqMod1 (QPhase.sumList xs (fun w => if w = u then QPhase.zsmul (-((2 ^ (ℓ - 1) : Nat) : Int)) (f w (fun _ => ⟨1, by omega⟩) - f w (fun _ => ⟨0, by omega⟩)) else 0)) 0) := by
      intro xs; induction xs with
      | nil => intro _; exact ⟨fun h => (by cases h), fun _ => QPhase.eqMod1_refl 0⟩
      | cons a tl ih =>
        intro hnd
        have ha_not : a ∉ tl := (List.nodup_cons.mp hnd).1
        have htl_nd : tl.Nodup := (List.nodup_cons.mp hnd).2
        have hih := ih htl_nd
        constructor
        · intro hmem; simp only [QPhase.sumList]
          by_cases hau : a = u
          · subst hau; simp only [↓reduceIte]
            exact QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (QPhase.eqMod1_refl _) (hih.2 ha_not))
              (QPhase.eqMod1_add_zero _)
          · simp only [hau, ↓reduceIte]
            have hin_tl : u ∈ tl := by
              cases hmem with
              | head => exact absurd rfl hau
              | tail _ ht => exact ht
            exact QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (QPhase.eqMod1_refl 0) (hih.1 hin_tl))
              (QPhase.eqMod1_zero_add _)
        · intro hnot; simp only [QPhase.sumList]
          have hau : a ≠ u := fun h => hnot (h ▸ List.Mem.head _)
          have hnt : u ∉ tl := fun h => hnot (List.Mem.tail _ h)
          simp only [hau, ↓reduceIte]
          exact QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (QPhase.eqMod1_refl 0) (hih.2 hnt))
            (QPhase.eqMod1_add_zero 0)
    exact (hcol (projDirs 2 ℓ) (nodup_projDirs 2 ℓ)).1 hu
  have hneg : QPhase.EqMod1
      (QPhase.zsmul (-((2 ^ (ℓ - 1) : Nat) : Int)) (f u (fun _ => ⟨1, by omega⟩) - f u (fun _ => ⟨0, by omega⟩)))
      (QPhase.mkFrac 1 2 (by omega)) :=
    QPhase.eqMod1_trans (QPhase.eqMod1_symm hRHS) (QPhase.eqMod1_trans (QPhase.eqMod1_symm hW_eq) hLHS)
  have hpos : QPhase.EqMod1
      (QPhase.nsmul (2 ^ (ℓ - 1)) (f u (fun _ => ⟨1, by omega⟩) - f u (fun _ => ⟨0, by omega⟩)))
      (QPhase.mkFrac 1 2 (by omega)) := by
    have h1 : QPhase.EqMod1
        (QPhase.nsmul (2 ^ (ℓ - 1)) (f u (fun _ => ⟨1, by omega⟩) - f u (fun _ => ⟨0, by omega⟩)))
        (-(QPhase.zsmul (-((2 ^ (ℓ - 1) : Nat) : Int)) (f u (fun _ => ⟨1, by omega⟩) - f u (fun _ => ⟨0, by omega⟩)))) := by
      apply QPhase.eqMod1_of_eqQ; unfold QPhase.nsmul QPhase.zsmul QPhase.EqQ
      generalize f u (fun _ => ⟨1, by omega⟩) - f u (fun _ => ⟨0, by omega⟩) = D
      change (((2 ^ (ℓ - 1) : Nat) : Int) * D.num) * (D.den : Int) =
             (-((-((2 ^ (ℓ - 1) : Nat) : Int)) * D.num)) * (D.den : Int)
      grind
    have h2 : QPhase.EqMod1 (-(QPhase.mkFrac 1 2 (by omega))) (QPhase.mkFrac 1 2 (by omega)) := by
      refine ⟨-1, ?_⟩; change (-1 : Int) * 2 - 1 * 2 = (-1 : Int) * (2 * 2); omega
    exact QPhase.eqMod1_trans h1 (QPhase.eqMod1_trans (QPhase.eqMod1_neg_congr hneg) h2)
  refine ⟨hpos, fun htriv => ?_⟩
  have hsub0 : QPhase.EqMod1 (f u (fun _ => ⟨1, by omega⟩) - f u (fun _ => ⟨0, by omega⟩)) 0 :=
    (QPhase.eqMod1_sub_zero_iff _ _).mpr htriv
  have h0 : QPhase.EqMod1 (QPhase.mkFrac 1 2 (by omega)) 0 :=
    QPhase.eqMod1_trans (QPhase.eqMod1_symm hpos)
      (QPhase.eqMod1_trans (QPhase.eqMod1_zsmul_congr _ hsub0) (eqMod1_zsmul_zero_as _))
  rw [QPhase.eqMod1_zero_iff] at h0
  obtain ⟨z, hz⟩ := h0
  change (1 : Int) = z * (2 : Int) at hz; omega

/-! ## 2. Theorem 3b: Universal 6-Qudit Non-Abelian Level-2 Stabilizer for `CCZ_p` (ALL Primes `p`) -/

/-- The 3-qudit `CCZ_p` phase: `φ_{CCZ}(x_0, x_1, x_2) = x_0 x_1 x_2 / p (mod 1)`. -/
def cczPhase {p : Nat} (hp : p > 0) (x : Vec p 3) : QPhase :=
  QPhase.mkFrac (((x ⟨0, by omega⟩).val * (x ⟨1, by omega⟩).val * (x ⟨2, by omega⟩).val : Nat) : Int) p hp

private theorem odd_qsite_comm_alg_aux (p halfP pm1 z : Int)
    (hpm1 : pm1 = p - 1) (hodd : 2 * halfP = p + 1)
    (hz : halfP * 1 * 1 * p + halfP * pm1 * pm1 * p = z * (p * p)) :
    (1 : Int) * p = (z - halfP * p + 2 * halfP - 1) * p * p := by
  grind

/--
**Theorem 3b (Universal 6-Qudit Non-Abelian Level-2 Stabilizer for `CCZ_p`)**:
For **every prime `p`**, `CCZ_p = D[x_0 x_1 x_2 / p]` is uniquely stabilized on `n = 6` qudits
(`r_{nonab} = 3` ancillas) by 6 explicit on-site level-2 generators `{g_0, g_1, g_2, P_0, P_1, P_2} ⊆ 𝒢^{(2), 6}`,
and `g_0, g_1` genuinely fail to commute on the full Hilbert space!
-/
theorem nonabelian_ccz_6qudit {p : Nat} (hp : IsPrime p) :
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
          g1.act R (g2.act R ψ_test) y_test ≠ g2.act R (g1.act R ψ_test) y_test) := by
  let halfP : Nat := (p + 1) / 2
  let qSite : Vec p 1 → QPhase := fun u =>
    if p = 2 then QPhase.mkFrac (-((u ⟨0, by omega⟩).val : Int)) 4 (by omega)
    else QPhase.mkFrac ((halfP * (u ⟨0, by omega⟩).val * (u ⟨0, by omega⟩).val : Nat) : Int) p hp.pos
  have hodd_halfP : p ≠ 2 → 2 * halfP = p + 1 := by
    intro hne
    have h2 : ¬(2 ∣ p) := by
      intro hdvd; rcases hp.2 2 hdvd with h1 | h2p <;> omega
    dsimp only [halfP]; omega
  have hqSite_lvl : InDiagClifford p 1 hp.pos 2 qSite := by
    by_cases hp2 : p = 2
    · intro s1 s2 u1 u2
      have h_s1 := (s1 ⟨0, by omega⟩).isLt
      have h_s2 := (s2 ⟨0, by omega⟩).isLt
      have h_u1 := (u1 ⟨0, by omega⟩).isLt
      have h_u2 := (u2 ⟨0, by omega⟩).isLt
      unfold delta qSite
      simp only [hp2, ↓reduceIte, vecAdd]
      generalize (s1 ⟨0, by omega⟩).val = S1 at h_s1 ⊢
      generalize (s2 ⟨0, by omega⟩).val = S2 at h_s2 ⊢
      generalize (u1 ⟨0, by omega⟩).val = U1 at h_u1 ⊢
      generalize (u2 ⟨0, by omega⟩).val = U2 at h_u2 ⊢
      subst hp2
      have hS1 : S1 = 0 ∨ S1 = 1 := by omega
      have hS2 : S2 = 0 ∨ S2 = 1 := by omega
      have hU1 : U1 = 0 ∨ U1 = 1 := by omega
      have hU2 : U2 = 0 ∨ U2 = 1 := by omega
      rcases hS1 with rfl | rfl <;> rcases hS2 with rfl | rfl <;> rcases hU1 with rfl | rfl <;> rcases hU2 with rfl | rfl
      all_goals
        first
        | exact ⟨0, by decide⟩
        | exact ⟨1, by decide⟩
        | exact ⟨-1, by decide⟩
    · intro s2 s1 u1 u2
      unfold delta qSite
      simp only [hp2, ↓reduceIte, vecAdd]
      have hquad : ∀ u : Vec p 1,
          QPhase.EqMod1
            ((QPhase.mkFrac ((halfP * ((((u ⟨0, by omega⟩).val + (s1 ⟨0, by omega⟩).val) % p + (s2 ⟨0, by omega⟩).val) % p) *
                                      ((((u ⟨0, by omega⟩).val + (s1 ⟨0, by omega⟩).val) % p + (s2 ⟨0, by omega⟩).val) % p) : Nat) : Int) p hp.pos -
              QPhase.mkFrac ((halfP * (((u ⟨0, by omega⟩).val + (s1 ⟨0, by omega⟩).val) % p) *
                                      (((u ⟨0, by omega⟩).val + (s1 ⟨0, by omega⟩).val) % p) : Nat) : Int) p hp.pos) -
             (QPhase.mkFrac ((halfP * (((u ⟨0, by omega⟩).val + (s2 ⟨0, by omega⟩).val) % p) *
                                      (((u ⟨0, by omega⟩).val + (s2 ⟨0, by omega⟩).val) % p) : Nat) : Int) p hp.pos -
              QPhase.mkFrac ((halfP * (u ⟨0, by omega⟩).val * (u ⟨0, by omega⟩).val : Nat) : Int) p hp.pos))
            (QPhase.mkFrac ((2 * halfP * (s1 ⟨0, by omega⟩).val * (s2 ⟨0, by omega⟩).val : Nat) : Int) p hp.pos) := by
        intro u
        let U := (u ⟨0, by omega⟩).val
        let S1 := (s1 ⟨0, by omega⟩).val
        let S2 := (s2 ⟨0, by omega⟩).val
        have hsq_mod : ∀ A : Nat, ∃ q : Int, (((A % p) * (A % p) : Nat) : Int) - ((A * A : Nat) : Int) = q * (p : Int) := by
          intro A
          have hd := Nat.div_add_mod A p
          have hc : ((p * (A / p) + A % p : Nat) : Int) = (A : Int) := congrArg Nat.cast hd
          simp only [Int.natCast_add, Int.natCast_mul] at hc
          refine ⟨-((A / p : Nat) : Int) * ((A : Int) + ((A % p : Nat) : Int)), ?_⟩
          simp only [Int.natCast_mul]; grind
        have hmod_ab : (((U + S1) % p + S2) % p) = (U + S1 + S2) % p := by rw [Nat.mod_add_mod]
        change QPhase.EqMod1
          ((QPhase.mkFrac ((halfP * (((U + S1) % p + S2) % p) * (((U + S1) % p + S2) % p) : Nat) : Int) p hp.pos -
            QPhase.mkFrac ((halfP * ((U + S1) % p) * ((U + S1) % p) : Nat) : Int) p hp.pos) -
           (QPhase.mkFrac ((halfP * ((U + S2) % p) * ((U + S2) % p) : Nat) : Int) p hp.pos -
            QPhase.mkFrac ((halfP * U * U : Nat) : Int) p hp.pos))
          (QPhase.mkFrac ((2 * halfP * S1 * S2 : Nat) : Int) p hp.pos)
        rw [hmod_ab]
        obtain ⟨q12, hq12⟩ := hsq_mod (U + S1 + S2)
        obtain ⟨q1, hq1⟩ := hsq_mod (U + S1)
        obtain ⟨q2, hq2⟩ := hsq_mod (U + S2)
        have hcomb : QPhase.EqQ
            ((QPhase.mkFrac ((halfP * ((U + S1 + S2) % p) * ((U + S1 + S2) % p) : Nat) : Int) p hp.pos -
              QPhase.mkFrac ((halfP * ((U + S1) % p) * ((U + S1) % p) : Nat) : Int) p hp.pos) -
             (QPhase.mkFrac ((halfP * ((U + S2) % p) * ((U + S2) % p) : Nat) : Int) p hp.pos -
              QPhase.mkFrac ((halfP * U * U : Nat) : Int) p hp.pos))
            (QPhase.mkFrac
              (((halfP : Int) * ((((U + S1 + S2) % p) * ((U + S1 + S2) % p) : Nat) : Int)) -
               ((halfP : Int) * ((((U + S1) % p) * ((U + S1) % p) : Nat) : Int)) -
               ((halfP : Int) * ((((U + S2) % p) * ((U + S2) % p) : Nat) : Int)) +
               ((halfP : Int) * ((U * U : Nat) : Int))) p hp.pos) := by
          unfold QPhase.EqQ
          change (((((halfP * ((U + S1 + S2) % p) * ((U + S1 + S2) % p) : Nat) : Int) * (p : Int) +
                    (-((halfP * ((U + S1) % p) * ((U + S1) % p) : Nat) : Int)) * (p : Int)) * ((p * p : Nat) : Int) +
                   (-(((halfP * ((U + S2) % p) * ((U + S2) % p) : Nat) : Int) * (p : Int) +
                      (-((halfP * U * U : Nat) : Int)) * (p : Int))) * ((p * p : Nat) : Int)) * (p : Int)) =
                 (((halfP : Int) * ((((U + S1 + S2) % p) * ((U + S1 + S2) % p) : Nat) : Int)) -
                  ((halfP : Int) * ((((U + S1) % p) * ((U + S1) % p) : Nat) : Int)) -
                  ((halfP : Int) * ((((U + S2) % p) * ((U + S2) % p) : Nat) : Int)) +
                  ((halfP : Int) * ((U * U : Nat) : Int))) * (((p * p) * (p * p) : Nat) : Int)
          simp only [Int.natCast_mul]; grind
        refine QPhase.eqMod1_trans (QPhase.eqMod1_of_eqQ hcomb) ?_
        refine ⟨(halfP : Int) * (q12 - q1 - q2), ?_⟩
        change (((halfP : Int) * ((((U + S1 + S2) % p) * ((U + S1 + S2) % p) : Nat) : Int) -
                 (halfP : Int) * ((((U + S1) % p) * ((U + S1) % p) : Nat) : Int) -
                 (halfP : Int) * ((((U + S2) % p) * ((U + S2) % p) : Nat) : Int) +
                 (halfP : Int) * ((U * U : Nat) : Int)) * (p : Int) -
                ((2 * halfP * S1 * S2 : Nat) : Int) * (p : Int)) =
               ((halfP : Int) * (q12 - q1 - q2)) * ((p : Int) * (p : Int))
        simp only [Int.natCast_mul, Int.natCast_add] at hq12 hq1 hq2 ⊢; grind
      exact QPhase.eqMod1_trans (hquad u1) (QPhase.eqMod1_symm (hquad u2))
  have hprod_id : ∀ a b : Fin p,
      QPhase.EqMod1
        (qSite (fun _ => ⟨(a.val + b.val) % p, Nat.mod_lt _ hp.pos⟩) - qSite (fun _ => a) - qSite (fun _ => b))
        (QPhase.mkFrac ((a.val * b.val : Nat) : Int) p hp.pos) := by
    intro a b; unfold qSite
    by_cases hp2 : p = 2
    · simp only [hp2, ↓reduceIte]
      have ha := a.isLt; have hb := b.isLt; subst hp2
      apply QPhase.eqMod1_of_eqQ; unfold QPhase.EqQ
      change ((((-((((a.val + b.val) % 2 : Nat) : Int))) * 4 + (-(-(a.val : Int))) * 4) * 4 +
               (-(-(b.val : Int))) * ((4 * 4 : Nat) : Int)) * 2) =
             ((a.val * b.val : Nat) : Int) * (((4 * 4) * 4 : Nat) : Int)
      have hab : (a.val : Int) + (b.val : Int) - (((a.val + b.val) % 2 : Nat) : Int) = 2 * ((a.val * b.val : Nat) : Int) := by
        have h0 : a.val = 0 ∨ a.val = 1 := by omega
        have h1 : b.val = 0 ∨ b.val = 1 := by omega
        rcases h0 with ha0 | ha1 <;> rcases h1 with hb0 | hb1 <;> simp [*]
      grind
    · simp only [hp2, ↓reduceIte]
      have hodd := hodd_halfP hp2
      have hd := Nat.div_add_mod (a.val + b.val) p
      have hc : ((p * ((a.val + b.val) / p) + (a.val + b.val) % p : Nat) : Int) = ((a.val + b.val : Nat) : Int) := congrArg Nat.cast hd
      simp only [Int.natCast_add, Int.natCast_mul] at hc
      have hcomb : QPhase.EqQ
          ((QPhase.mkFrac ((halfP * ((a.val + b.val) % p) * ((a.val + b.val) % p) : Nat) : Int) p hp.pos -
            QPhase.mkFrac ((halfP * a.val * a.val : Nat) : Int) p hp.pos) -
           QPhase.mkFrac ((halfP * b.val * b.val : Nat) : Int) p hp.pos)
          (QPhase.mkFrac
            ((halfP : Int) * ((((a.val + b.val) % p) * ((a.val + b.val) % p) : Nat) : Int) -
             (halfP : Int) * ((a.val * a.val : Nat) : Int) -
             (halfP : Int) * ((b.val * b.val : Nat) : Int)) p hp.pos) := by
        unfold QPhase.EqQ
        change (((((halfP * ((a.val + b.val) % p) * ((a.val + b.val) % p) : Nat) : Int) * (p : Int) +
                  (-((halfP * a.val * a.val : Nat) : Int)) * (p : Int)) * (p : Int) +
                 (-((halfP * b.val * b.val : Nat) : Int)) * ((p * p : Nat) : Int)) * (p : Int)) =
               (((halfP : Int) * ((((a.val + b.val) % p) * ((a.val + b.val) % p) : Nat) : Int) -
                 (halfP : Int) * ((a.val * a.val : Nat) : Int) -
                 (halfP : Int) * ((b.val * b.val : Nat) : Int))) * (((p * p) * p : Nat) : Int)
        simp only [Int.natCast_mul]; grind
      refine QPhase.eqMod1_trans (QPhase.eqMod1_of_eqQ hcomb) ?_
      let q_wrap : Int := -(((a.val + b.val) / p : Nat) : Int) * ((a.val : Int) + (b.val : Int) + (((a.val + b.val) % p : Nat) : Int))
      refine ⟨(halfP : Int) * q_wrap + ((a.val * b.val : Nat) : Int), ?_⟩
      change (((halfP : Int) * ((((a.val + b.val) % p) * ((a.val + b.val) % p) : Nat) : Int) -
               (halfP : Int) * ((a.val * a.val : Nat) : Int) -
               (halfP : Int) * ((b.val * b.val : Nat) : Int)) * (p : Int) -
              ((a.val * b.val : Nat) : Int) * (p : Int)) =
             ((halfP : Int) * q_wrap + ((a.val * b.val : Nat) : Int)) * ((p : Int) * (p : Int))
      have hodd_i : (2 : Int) * (halfP : Int) = (p : Int) + 1 := by omega
      dsimp only [q_wrap]; simp only [Int.natCast_mul]; grind
  have hlin_lvl : ∀ (coeff : Int),
      InDiagClifford p 1 hp.pos 2 (fun u => QPhase.mkFrac (coeff * ((u ⟨0, by omega⟩).val : Int)) p hp.pos) := by
    intro coeff
    apply inDiagClifford_mono_le (show 1 ≤ 2 by omega)
    intro s u1 u2
    have hd : ∀ u : Vec p 1,
        QPhase.EqMod1 (delta hp.pos s (fun w => QPhase.mkFrac (coeff * ((w ⟨0, by omega⟩).val : Int)) p hp.pos) u)
          (QPhase.mkFrac (coeff * ((s ⟨0, by omega⟩).val : Int)) p hp.pos) := by
      intro u; unfold delta; simp only [vecAdd]
      have hdm := Nat.div_add_mod ((u ⟨0, by omega⟩).val + (s ⟨0, by omega⟩).val) p
      have hc : ((p * (((u ⟨0, by omega⟩).val + (s ⟨0, by omega⟩).val) / p) +
                  ((u ⟨0, by omega⟩).val + (s ⟨0, by omega⟩).val) % p : Nat) : Int) =
                (((u ⟨0, by omega⟩).val + (s ⟨0, by omega⟩).val : Nat) : Int) := congrArg Nat.cast hdm
      simp only [Int.natCast_add, Int.natCast_mul] at hc
      refine ⟨-(coeff * ((((u ⟨0, by omega⟩).val + (s ⟨0, by omega⟩).val) / p : Nat) : Int)), ?_⟩
      change ((coeff * ((((u ⟨0, by omega⟩).val + (s ⟨0, by omega⟩).val) % p : Nat) : Int)) * (p : Int) +
              (-(coeff * ((u ⟨0, by omega⟩).val : Int))) * (p : Int)) * (p : Int) -
             (coeff * ((s ⟨0, by omega⟩).val : Int)) * ((p * p : Nat) : Int) =
             (-(coeff * ((((u ⟨0, by omega⟩).val + (s ⟨0, by omega⟩).val) / p : Nat) : Int))) * (((p * p : Nat) : Int) * (p : Int))
      simp only [Int.natCast_mul]; grind
    exact QPhase.eqMod1_trans (hd u1) (QPhase.eqMod1_symm (hd u2))
  have hneg_qSite_lvl : InDiagClifford p 1 hp.pos 2 (fun u => -(qSite u)) := inDiagClifford_neg hqSite_lvl
  let v0 : Vec p 6 := fun i => if i.val = 0 ∨ i.val = 4 ∨ i.val = 5 then ⟨1, by have := hp.1; omega⟩ else ⟨0, hp.pos⟩
  let v1 : Vec p 6 := fun i => if i.val = 1 ∨ i.val = 3 ∨ i.val = 5 then ⟨1, by have := hp.1; omega⟩ else ⟨0, hp.pos⟩
  let v2 : Vec p 6 := fun i => if i.val = 2 ∨ i.val = 3 ∨ i.val = 4 then ⟨1, by have := hp.1; omega⟩ else ⟨0, hp.pos⟩
  let g0 : OnSiteStabOp p 6 2 hp.pos :=
    { shift := v0
      sitePhases := fun i u => if i.val = 3 then qSite u else if i.val = 1 ∨ i.val = 2 then -(qSite u) else 0
      level_ok := fun i => by
        by_cases h3 : i.val = 3
        · simp only [h3, ↓reduceIte]; exact hqSite_lvl
        · by_cases h12 : i.val = 1 ∨ i.val = 2
          · simp only [h3, ↓reduceIte]; simp only [h12, ↓reduceIte]; exact hneg_qSite_lvl
          · simp only [h3, ↓reduceIte]; simp only [h12, ↓reduceIte]; exact inDiagClifford_zero_fun hp.pos }
  let g1 : OnSiteStabOp p 6 2 hp.pos :=
    { shift := v1
      sitePhases := fun i u => if i.val = 4 then qSite u else if i.val = 0 ∨ i.val = 2 then -(qSite u) else 0
      level_ok := fun i => by
        by_cases h4 : i.val = 4
        · simp only [h4, ↓reduceIte]; exact hqSite_lvl
        · by_cases h02 : i.val = 0 ∨ i.val = 2
          · simp only [h4, ↓reduceIte]; simp only [h02, ↓reduceIte]; exact hneg_qSite_lvl
          · simp only [h4, ↓reduceIte]; simp only [h02, ↓reduceIte]; exact inDiagClifford_zero_fun hp.pos }
  let g2 : OnSiteStabOp p 6 2 hp.pos :=
    { shift := v2
      sitePhases := fun i u => if i.val = 5 then qSite u else if i.val = 0 ∨ i.val = 1 then -(qSite u) else 0
      level_ok := fun i => by
        by_cases h5 : i.val = 5
        · simp only [h5, ↓reduceIte]; exact hqSite_lvl
        · by_cases h01 : i.val = 0 ∨ i.val = 1
          · simp only [h5, ↓reduceIte]; simp only [h01, ↓reduceIte]; exact hneg_qSite_lvl
          · simp only [h5, ↓reduceIte]; simp only [h01, ↓reduceIte]; exact inDiagClifford_zero_fun hp.pos }
  let P0 : OnSiteStabOp p 6 2 hp.pos :=
    { shift := vecZero p 6 hp.pos
      sitePhases := fun i u =>
        if i.val = 3 then QPhase.mkFrac (1 * ((u ⟨0, by omega⟩).val : Int)) p hp.pos
        else if i.val = 1 ∨ i.val = 2 then QPhase.mkFrac ((-1) * ((u ⟨0, by omega⟩).val : Int)) p hp.pos else 0
      level_ok := fun i => by
        by_cases h3 : i.val = 3
        · simp only [h3, ↓reduceIte]; exact hlin_lvl 1
        · by_cases h12 : i.val = 1 ∨ i.val = 2
          · simp only [h3, ↓reduceIte]; simp only [h12, ↓reduceIte]; exact hlin_lvl (-1)
          · simp only [h3, ↓reduceIte]; simp only [h12, ↓reduceIte]; exact inDiagClifford_zero_fun hp.pos }
  let P1 : OnSiteStabOp p 6 2 hp.pos :=
    { shift := vecZero p 6 hp.pos
      sitePhases := fun i u =>
        if i.val = 4 then QPhase.mkFrac (1 * ((u ⟨0, by omega⟩).val : Int)) p hp.pos
        else if i.val = 0 ∨ i.val = 2 then QPhase.mkFrac ((-1) * ((u ⟨0, by omega⟩).val : Int)) p hp.pos else 0
      level_ok := fun i => by
        by_cases h4 : i.val = 4
        · simp only [h4, ↓reduceIte]; exact hlin_lvl 1
        · by_cases h02 : i.val = 0 ∨ i.val = 2
          · simp only [h4, ↓reduceIte]; simp only [h02, ↓reduceIte]; exact hlin_lvl (-1)
          · simp only [h4, ↓reduceIte]; simp only [h02, ↓reduceIte]; exact inDiagClifford_zero_fun hp.pos }
  let P2 : OnSiteStabOp p 6 2 hp.pos :=
    { shift := vecZero p 6 hp.pos
      sitePhases := fun i u =>
        if i.val = 5 then QPhase.mkFrac (1 * ((u ⟨0, by omega⟩).val : Int)) p hp.pos
        else if i.val = 0 ∨ i.val = 1 then QPhase.mkFrac ((-1) * ((u ⟨0, by omega⟩).val : Int)) p hp.pos else 0
      level_ok := fun i => by
        by_cases h5 : i.val = 5
        · simp only [h5, ↓reduceIte]; exact hlin_lvl 1
        · by_cases h01 : i.val = 0 ∨ i.val = 1
          · simp only [h5, ↓reduceIte]; simp only [h01, ↓reduceIte]; exact hlin_lvl (-1)
          · simp only [h5, ↓reduceIte]; simp only [h01, ↓reduceIte]; exact inDiagClifford_zero_fun hp.pos }
  let gens : List (OnSiteStabOp p 6 2 hp.pos) := [g0, g1, g2, P0, P1, P2]
  refine ⟨gens, rfl, fun K R => ?_⟩
  intro V6 ψ_ccz
  have hfin6 := finRange_six
  have hvecSub0 : ∀ y : Vec p 6, vecSub hp.pos y (vecZero p 6 hp.pos) = y := by
    intro y; funext i; apply Fin.ext; simp [vecSub, vecZero, Nat.mod_eq_of_lt (y i).isLt]
  have hg0_phase : ∀ y : Vec p 6,
      QPhase.EqMod1 (QPhase.sumList (List.finRange 6) (fun i => g0.sitePhases i (fun _ => y i)))
        (qSite (fun _ => y ⟨3, by omega⟩) - qSite (fun _ => y ⟨1, by omega⟩) - qSite (fun _ => y ⟨2, by omega⟩)) := by
    intro y; rw [hfin6]; simp only [QPhase.sumList, g0]
    generalize qSite (fun _ => y ⟨1, by omega⟩) = A
    generalize qSite (fun _ => y ⟨2, by omega⟩) = B
    generalize qSite (fun _ => y ⟨3, by omega⟩) = C
    apply QPhase.eqMod1_of_eqQ; unfold QPhase.EqQ
    change (((0 : Int) * (((A.den * (B.den * (C.den * (1 * (1 * 1))))) : Nat) : Int) +
              ((-A.num) * ((B.den * (C.den * (1 * (1 * 1))) : Nat) : Int) +
               ((-B.num) * ((C.den * (1 * (1 * 1)) : Nat) : Int) +
                (C.num * ((1 * (1 * 1) : Nat) : Int) +
                 (0 * ((1 * 1 : Nat) : Int) + (0 * 1 + 0 * 1) * 1) * (C.den : Int)) * (B.den : Int)) * (A.den : Int)) * 1) *
             (((C.den * A.den) * B.den : Nat) : Int)) =
           (((C.num * (A.den : Int) + (-A.num) * (C.den : Int)) * (B.den : Int) + (-B.num) * ((C.den * A.den : Nat) : Int)) *
            ((1 * (A.den * (B.den * (C.den * (1 * (1 * 1))))) : Nat) : Int))
    simp only [Int.natCast_mul]; grind
  have hg1_phase : ∀ y : Vec p 6,
      QPhase.EqMod1 (QPhase.sumList (List.finRange 6) (fun i => g1.sitePhases i (fun _ => y i)))
        (qSite (fun _ => y ⟨4, by omega⟩) - qSite (fun _ => y ⟨0, by omega⟩) - qSite (fun _ => y ⟨2, by omega⟩)) := by
    intro y; rw [hfin6]; simp only [QPhase.sumList, g1]
    generalize qSite (fun _ => y ⟨0, by omega⟩) = A
    generalize qSite (fun _ => y ⟨2, by omega⟩) = B
    generalize qSite (fun _ => y ⟨4, by omega⟩) = C
    apply QPhase.eqMod1_of_eqQ; unfold QPhase.EqQ
    change (((-A.num) * ((1 * (B.den * (1 * (C.den * (1 * 1)))) : Nat) : Int) +
             ((0 : Int) * ((B.den * (1 * (C.den * (1 * 1))) : Nat) : Int) +
              ((-B.num) * ((1 * (C.den * (1 * 1)) : Nat) : Int) +
               ((0 : Int) * ((C.den * (1 * 1) : Nat) : Int) +
                (C.num * ((1 * 1 : Nat) : Int) + (0 * 1 + 0 * 1) * (C.den : Int)) * 1) * (B.den : Int)) * 1) * (A.den : Int)) *
            (((C.den * A.den) * B.den : Nat) : Int)) =
           (((C.num * (A.den : Int) + (-A.num) * (C.den : Int)) * (B.den : Int) + (-B.num) * ((C.den * A.den : Nat) : Int)) *
            ((A.den * (1 * (B.den * (1 * (C.den * (1 * 1))))) : Nat) : Int))
    simp only [Int.natCast_mul]; grind
  have hg2_phase : ∀ y : Vec p 6,
      QPhase.EqMod1 (QPhase.sumList (List.finRange 6) (fun i => g2.sitePhases i (fun _ => y i)))
        (qSite (fun _ => y ⟨5, by omega⟩) - qSite (fun _ => y ⟨0, by omega⟩) - qSite (fun _ => y ⟨1, by omega⟩)) := by
    intro y; rw [hfin6]; simp only [QPhase.sumList, g2]
    generalize qSite (fun _ => y ⟨0, by omega⟩) = A
    generalize qSite (fun _ => y ⟨1, by omega⟩) = B
    generalize qSite (fun _ => y ⟨5, by omega⟩) = C
    apply QPhase.eqMod1_of_eqQ; unfold QPhase.EqQ
    change (((-A.num) * ((B.den * (1 * (1 * (1 * (C.den * 1)))) : Nat) : Int) +
             ((-B.num) * ((1 * (1 * (1 * (C.den * 1))) : Nat) : Int) +
              ((0 : Int) * ((1 * (1 * (C.den * 1)) : Nat) : Int) +
               ((0 : Int) * ((1 * (C.den * 1) : Nat) : Int) +
                ((0 : Int) * ((C.den * 1 : Nat) : Int) + (C.num * 1 + 0 * (C.den : Int)) * 1) * 1) * 1) * (B.den : Int)) * (A.den : Int)) *
            (((C.den * A.den) * B.den : Nat) : Int)) =
           (((C.num * (A.den : Int) + (-A.num) * (C.den : Int)) * (B.den : Int) + (-B.num) * ((C.den * A.den : Nat) : Int)) *
            ((A.den * (B.den * (1 * (1 * (1 * (C.den * 1))))) : Nat) : Int))
    simp only [Int.natCast_mul]; grind
  have hpar_iff : ∀ A B C : Nat, A < p → B < p → C < p →
      (QPhase.EqMod1 (QPhase.mkFrac ((C : Int) - (A : Int) - (B : Int)) p hp.pos) 0 ↔ C = (A + B) % p) := by
    intro A B C hA hB hC
    rw [QPhase.eqMod1_zero_iff]
    change (∃ z : Int, (C : Int) - (A : Int) - (B : Int) = z * (p : Int)) ↔ C = (A + B) % p
    have hd := Nat.div_add_mod (A + B) p
    have hlt := Nat.mod_lt (A + B) hp.pos
    have hc : ((p * ((A + B) / p) + (A + B) % p : Nat) : Int) = ((A + B : Nat) : Int) := congrArg Nat.cast hd
    simp only [Int.natCast_add, Int.natCast_mul] at hc
    constructor
    · rintro ⟨z, hz⟩
      let w : Int := z + (((A + B) / p : Nat) : Int)
      have hw : (C : Int) - (((A + B) % p : Nat) : Int) = w * (p : Int) := by dsimp only [w]; grind
      have hw0 : w = 0 := by
        by_cases hwp : w ≥ 1
        · have : w * (p : Int) ≥ 1 * (p : Int) := Int.mul_le_mul_of_nonneg_right hwp (by omega); omega
        · by_cases hwn : w ≤ -1
          · have : w * (p : Int) ≤ (-1) * (p : Int) := Int.mul_le_mul_of_nonneg_right hwn (by omega); omega
          · omega
      rw [hw0] at hw; omega
    · intro heq; refine ⟨-(((A + B) / p : Nat) : Int), ?_⟩; grind
  have hP0_phase : ∀ y : Vec p 6,
      QPhase.EqMod1 (QPhase.sumList (List.finRange 6) (fun i => P0.sitePhases i (fun _ => y i)))
        (QPhase.mkFrac (((y ⟨3, by omega⟩).val : Int) - ((y ⟨1, by omega⟩).val : Int) - ((y ⟨2, by omega⟩).val : Int)) p hp.pos) := by
    intro y; rw [hfin6]; simp only [QPhase.sumList, P0]
    generalize ((y ⟨1, by omega⟩).val : Int) = A
    generalize ((y ⟨2, by omega⟩).val : Int) = B
    generalize ((y ⟨3, by omega⟩).val : Int) = C
    apply QPhase.eqMod1_of_eqQ; unfold QPhase.EqQ
    change (((0 : Int) * ((p * (p * (p * (1 * (1 * 1)))) : Nat) : Int) +
              (((-1) * A) * ((p * (p * (1 * (1 * 1))) : Nat) : Int) +
               (((-1) * B) * ((p * (1 * (1 * 1)) : Nat) : Int) +
                ((1 * C) * ((1 * (1 * 1) : Nat) : Int) +
                 (0 * ((1 * 1 : Nat) : Int) + (0 * 1 + 0 * 1) * 1) * (p : Int)) * (p : Int)) * (p : Int)) * 1) * (p : Int)) =
           ((C - A - B) * ((1 * (p * (p * (p * (1 * (1 * 1))))) : Nat) : Int))
    simp only [Int.natCast_mul]; grind
  have hP1_phase : ∀ y : Vec p 6,
      QPhase.EqMod1 (QPhase.sumList (List.finRange 6) (fun i => P1.sitePhases i (fun _ => y i)))
        (QPhase.mkFrac (((y ⟨4, by omega⟩).val : Int) - ((y ⟨0, by omega⟩).val : Int) - ((y ⟨2, by omega⟩).val : Int)) p hp.pos) := by
    intro y; rw [hfin6]; simp only [QPhase.sumList, P1]
    generalize ((y ⟨0, by omega⟩).val : Int) = A
    generalize ((y ⟨2, by omega⟩).val : Int) = B
    generalize ((y ⟨4, by omega⟩).val : Int) = C
    apply QPhase.eqMod1_of_eqQ; unfold QPhase.EqQ
    change ((((-1) * A) * ((1 * (p * (1 * (p * (1 * 1)))) : Nat) : Int) +
              (0 * ((p * (1 * (p * (1 * 1))) : Nat) : Int) +
               (((-1) * B) * ((1 * (p * (1 * 1)) : Nat) : Int) +
                (0 * ((p * (1 * 1) : Nat) : Int) +
                 ((1 * C) * ((1 * 1 : Nat) : Int) + (0 * 1 + 0 * 1) * (p : Int)) * 1) * (p : Int)) * 1) * (p : Int)) * (p : Int)) =
           ((C - A - B) * ((p * (1 * (p * (1 * (p * (1 * 1))))) : Nat) : Int))
    simp only [Int.natCast_mul]; grind
  have hP2_phase : ∀ y : Vec p 6,
      QPhase.EqMod1 (QPhase.sumList (List.finRange 6) (fun i => P2.sitePhases i (fun _ => y i)))
        (QPhase.mkFrac (((y ⟨5, by omega⟩).val : Int) - ((y ⟨0, by omega⟩).val : Int) - ((y ⟨1, by omega⟩).val : Int)) p hp.pos) := by
    intro y; rw [hfin6]; simp only [QPhase.sumList, P2]
    generalize ((y ⟨0, by omega⟩).val : Int) = A
    generalize ((y ⟨1, by omega⟩).val : Int) = B
    generalize ((y ⟨5, by omega⟩).val : Int) = C
    apply QPhase.eqMod1_of_eqQ; unfold QPhase.EqQ
    change ((((-1) * A) * ((p * (1 * (1 * (1 * (p * 1)))) : Nat) : Int) +
              (((-1) * B) * ((1 * (1 * (1 * (p * 1))) : Nat) : Int) +
               (0 * ((1 * (1 * (p * 1)) : Nat) : Int) +
                (0 * ((1 * (p * 1) : Nat) : Int) +
                 (0 * ((p * 1 : Nat) : Int) + ((1 * C) * 1 + 0 * (p : Int)) * 1) * 1) * 1) * (p : Int)) * (p : Int)) * (p : Int)) =
           ((C - A - B) * ((p * (p * (1 * (1 * (1 * (p * 1))))) : Nat) : Int))
    simp only [Int.natCast_mul]; grind
  have hsub1_mod : ∀ a b : Nat, a < p → b < p →
      (((a + p - 1) % p + b) % p) = ((a + b) % p + p - 1) % p := by
    intro a b ha hb
    apply mod_add_cancel (S := 1) hp.pos (Nat.mod_lt _ hp.pos) (Nat.mod_lt _ hp.pos)
    rw [Nat.add_mod_mod, Nat.add_mod_mod]
    have hR : (1 + ((a + b) % p + p - 1)) % p = (a + b) % p := by
      have : 1 + ((a + b) % p + p - 1) = (a + b) % p + p := by have := hp.1; omega
      rw [this, Nat.add_mod_right, Nat.mod_mod]
    rw [hR]
    have hL : (1 + ((a + p - 1) % p + b)) % p = ((1 + (a + p - 1) % p) + b) % p := by congr 1; omega
    have h1a : (1 + (a + p - 1) % p) % p = a := by
      rw [Nat.add_mod_mod]
      have : 1 + (a + p - 1) = a + p := by have := hp.1; omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
    rw [hL, Nat.add_mod (1 + (a + p - 1) % p), h1a, ← Nat.mod_eq_of_lt ha, ← Nat.add_mod, Nat.mod_eq_of_lt ha]
  have hsub1_inj : ∀ a b : Nat, a < p → b < p → ((a + p - 1) % p = (b + p - 1) % p ↔ a = b) := by
    intro a b ha hb; constructor
    · intro h
      have h1 : ∀ t, t < p → (1 + (t + p - 1) % p) % p = t := by
        intro t ht; rw [Nat.add_mod_mod]
        have : 1 + (t + p - 1) = t + p := by have := hp.1; omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
      rw [← h1 a ha, ← h1 b hb, h]
    · intro h; rw [h]
  have hV6_v0 : ∀ y, V6 (vecSub hp.pos y v0) ↔ V6 y := by
    intro y
    have hc0 : (vecSub hp.pos y v0 ⟨0, by omega⟩).val = ((y ⟨0, by omega⟩).val + p - 1) % p := by
      dsimp only [vecSub, v0]; simp
    have hc1 : (vecSub hp.pos y v0 ⟨1, by omega⟩).val = (y ⟨1, by omega⟩).val := by
      dsimp only [vecSub, v0]; simp [Nat.add_mod_right]; exact Nat.mod_eq_of_lt (y 1).isLt
    have hc2 : (vecSub hp.pos y v0 ⟨2, by omega⟩).val = (y ⟨2, by omega⟩).val := by
      dsimp only [vecSub, v0]; simp [Nat.add_mod_right]; exact Nat.mod_eq_of_lt (y 2).isLt
    have hc3 : (vecSub hp.pos y v0 ⟨3, by omega⟩).val = (y ⟨3, by omega⟩).val := by
      dsimp only [vecSub, v0]; simp [Nat.add_mod_right]; exact Nat.mod_eq_of_lt (y 3).isLt
    have hc4 : (vecSub hp.pos y v0 ⟨4, by omega⟩).val = ((y ⟨4, by omega⟩).val + p - 1) % p := by
      dsimp only [vecSub, v0]; simp
    have hc5 : (vecSub hp.pos y v0 ⟨5, by omega⟩).val = ((y ⟨5, by omega⟩).val + p - 1) % p := by
      dsimp only [vecSub, v0]; simp
    dsimp only [V6]
    rw [hc0, hc1, hc2, hc3, hc4, hc5,
        hsub1_mod (y ⟨0, by omega⟩).val (y ⟨2, by omega⟩).val (y ⟨0, by omega⟩).isLt (y ⟨2, by omega⟩).isLt,
        hsub1_mod (y ⟨0, by omega⟩).val (y ⟨1, by omega⟩).val (y ⟨0, by omega⟩).isLt (y ⟨1, by omega⟩).isLt,
        hsub1_inj (y ⟨4, by omega⟩).val _ (y ⟨4, by omega⟩).isLt (Nat.mod_lt _ hp.pos),
        hsub1_inj (y ⟨5, by omega⟩).val _ (y ⟨5, by omega⟩).isLt (Nat.mod_lt _ hp.pos)]
  have hV6_v1 : ∀ y, V6 (vecSub hp.pos y v1) ↔ V6 y := by
    intro y
    have hc0 : (vecSub hp.pos y v1 ⟨0, by omega⟩).val = (y ⟨0, by omega⟩).val := by
      dsimp only [vecSub, v1]; simp [Nat.add_mod_right]; exact Nat.mod_eq_of_lt (y 0).isLt
    have hc1 : (vecSub hp.pos y v1 ⟨1, by omega⟩).val = ((y ⟨1, by omega⟩).val + p - 1) % p := by
      dsimp only [vecSub, v1]; simp
    have hc2 : (vecSub hp.pos y v1 ⟨2, by omega⟩).val = (y ⟨2, by omega⟩).val := by
      dsimp only [vecSub, v1]; simp [Nat.add_mod_right]; exact Nat.mod_eq_of_lt (y 2).isLt
    have hc3 : (vecSub hp.pos y v1 ⟨3, by omega⟩).val = ((y ⟨3, by omega⟩).val + p - 1) % p := by
      dsimp only [vecSub, v1]; simp
    have hc4 : (vecSub hp.pos y v1 ⟨4, by omega⟩).val = (y ⟨4, by omega⟩).val := by
      dsimp only [vecSub, v1]; simp [Nat.add_mod_right]; exact Nat.mod_eq_of_lt (y 4).isLt
    have hc5 : (vecSub hp.pos y v1 ⟨5, by omega⟩).val = ((y ⟨5, by omega⟩).val + p - 1) % p := by
      dsimp only [vecSub, v1]; simp
    dsimp only [V6]
    rw [hc0, hc1, hc2, hc3, hc4, hc5,
        hsub1_mod (y ⟨1, by omega⟩).val (y ⟨2, by omega⟩).val (y ⟨1, by omega⟩).isLt (y ⟨2, by omega⟩).isLt]
    have hsw : ((y ⟨0, by omega⟩).val + ((y ⟨1, by omega⟩).val + p - 1) % p) % p =
               (((y ⟨1, by omega⟩).val + p - 1) % p + (y ⟨0, by omega⟩).val) % p := by rw [Nat.add_comm]
    rw [hsw, hsub1_mod (y ⟨1, by omega⟩).val (y ⟨0, by omega⟩).val (y ⟨1, by omega⟩).isLt (y ⟨0, by omega⟩).isLt,
        Nat.add_comm (y ⟨1, by omega⟩).val (y ⟨0, by omega⟩).val,
        hsub1_inj (y ⟨3, by omega⟩).val _ (y ⟨3, by omega⟩).isLt (Nat.mod_lt _ hp.pos),
        hsub1_inj (y ⟨5, by omega⟩).val _ (y ⟨5, by omega⟩).isLt (Nat.mod_lt _ hp.pos)]
  have hV6_v2 : ∀ y, V6 (vecSub hp.pos y v2) ↔ V6 y := by
    intro y
    have hc0 : (vecSub hp.pos y v2 ⟨0, by omega⟩).val = (y ⟨0, by omega⟩).val := by
      dsimp only [vecSub, v2]; simp [Nat.add_mod_right]; exact Nat.mod_eq_of_lt (y 0).isLt
    have hc1 : (vecSub hp.pos y v2 ⟨1, by omega⟩).val = (y ⟨1, by omega⟩).val := by
      dsimp only [vecSub, v2]; simp [Nat.add_mod_right]; exact Nat.mod_eq_of_lt (y 1).isLt
    have hc2 : (vecSub hp.pos y v2 ⟨2, by omega⟩).val = ((y ⟨2, by omega⟩).val + p - 1) % p := by
      dsimp only [vecSub, v2]; simp
    have hc3 : (vecSub hp.pos y v2 ⟨3, by omega⟩).val = ((y ⟨3, by omega⟩).val + p - 1) % p := by
      dsimp only [vecSub, v2]; simp
    have hc4 : (vecSub hp.pos y v2 ⟨4, by omega⟩).val = ((y ⟨4, by omega⟩).val + p - 1) % p := by
      dsimp only [vecSub, v2]; simp
    have hc5 : (vecSub hp.pos y v2 ⟨5, by omega⟩).val = (y ⟨5, by omega⟩).val := by
      dsimp only [vecSub, v2]; simp [Nat.add_mod_right]; exact Nat.mod_eq_of_lt (y 5).isLt
    dsimp only [V6]
    rw [hc0, hc1, hc2, hc3, hc4, hc5]
    have hs1 : ((y ⟨1, by omega⟩).val + ((y ⟨2, by omega⟩).val + p - 1) % p) % p =
               (((y ⟨1, by omega⟩).val + (y ⟨2, by omega⟩).val) % p + p - 1) % p := by
      rw [Nat.add_comm (y ⟨1, by omega⟩).val _,
          hsub1_mod (y ⟨2, by omega⟩).val (y ⟨1, by omega⟩).val (y ⟨2, by omega⟩).isLt (y ⟨1, by omega⟩).isLt,
          Nat.add_comm (y ⟨2, by omega⟩).val (y ⟨1, by omega⟩).val]
    have hs2 : ((y ⟨0, by omega⟩).val + ((y ⟨2, by omega⟩).val + p - 1) % p) % p =
               (((y ⟨0, by omega⟩).val + (y ⟨2, by omega⟩).val) % p + p - 1) % p := by
      rw [Nat.add_comm (y ⟨0, by omega⟩).val _,
          hsub1_mod (y ⟨2, by omega⟩).val (y ⟨0, by omega⟩).val (y ⟨2, by omega⟩).isLt (y ⟨0, by omega⟩).isLt,
          Nat.add_comm (y ⟨2, by omega⟩).val (y ⟨0, by omega⟩).val]
    rw [hs1, hs2,
        hsub1_inj (y ⟨3, by omega⟩).val _ (y ⟨3, by omega⟩).isLt (Nat.mod_lt _ hp.pos),
        hsub1_inj (y ⟨4, by omega⟩).val _ (y ⟨4, by omega⟩).isLt (Nat.mod_lt _ hp.pos)]
  -- Helper: modular arithmetic for `cczPhase(x) - cczPhase(x - e_j)`!
  have hccz_step : ∀ a b c : Nat, a < p →
      QPhase.EqMod1
        (QPhase.mkFrac ((b * c : Nat) : Int) p hp.pos +
         QPhase.mkFrac ((((a + p - 1) % p * b * c : Nat) : Int)) p hp.pos)
        (QPhase.mkFrac ((a * b * c : Nat) : Int) p hp.pos) := by
    intro a b c ha
    have hdm := Nat.div_add_mod (a + p - 1) p
    have hc : ((p * ((a + p - 1) / p) + (a + p - 1) % p : Nat) : Int) = ((a + p - 1 : Nat) : Int) := congrArg Nat.cast hdm
    simp only [Int.natCast_add, Int.natCast_mul] at hc
    have hsub : ((a + p - 1 : Nat) : Int) = (a : Int) + (p : Int) - 1 := by have := hp.1; omega
    refine ⟨(1 - (((a + p - 1) / p : Nat) : Int)) * ((b * c : Nat) : Int), ?_⟩
    change (((b * c : Nat) : Int) * (p : Int) + ((((a + p - 1) % p * b * c : Nat) : Int)) * (p : Int)) * (p : Int) -
           ((a * b * c : Nat) : Int) * ((p * p : Nat) : Int) =
           ((1 - (((a + p - 1) / p : Nat) : Int)) * ((b * c : Nat) : Int)) * (((p * p : Nat) : Int) * (p : Int))
    simp only [Int.natCast_mul]; grind
  -- Action of `g0, g1, g2` on any `y ∈ V6` multiplies `ψ(y - vj)` by `χ(ccz(y) - ccz(y - vj))`!
  have hg0_on_V6 : ∀ y : Vec p 6, V6 y →
      QPhase.EqMod1 (QPhase.sumList (List.finRange 6) (fun i => g0.sitePhases i (fun _ => vecSub hp.pos y v0 i)) +
                     cczPhase hp.pos (fun i => vecSub hp.pos y v0 ⟨i.val, by omega⟩))
                    (cczPhase hp.pos (fun i => y ⟨i.val, by omega⟩)) := by
    intro y hy
    have hy' := (hV6_v0 y).mpr hy
    refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (hg0_phase (vecSub hp.pos y v0)) (QPhase.eqMod1_refl _)) ?_
    have h3 : vecSub hp.pos y v0 ⟨3, by omega⟩ =
              ⟨((vecSub hp.pos y v0 ⟨1, by omega⟩).val + (vecSub hp.pos y v0 ⟨2, by omega⟩).val) % p, Nat.mod_lt _ hp.pos⟩ :=
      Fin.ext hy'.1
    rw [h3]
    refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (hprod_id _ _) (QPhase.eqMod1_refl _)) ?_
    have hc0 : (vecSub hp.pos y v0 ⟨0, by omega⟩).val = ((y ⟨0, by omega⟩).val + p - 1) % p := by
      dsimp only [vecSub, v0]; simp
    have hc1 : (vecSub hp.pos y v0 ⟨1, by omega⟩).val = (y ⟨1, by omega⟩).val := by
      dsimp only [vecSub, v0]; simp [Nat.add_mod_right]; exact Nat.mod_eq_of_lt (y 1).isLt
    have hc2 : (vecSub hp.pos y v0 ⟨2, by omega⟩).val = (y ⟨2, by omega⟩).val := by
      dsimp only [vecSub, v0]; simp [Nat.add_mod_right]; exact Nat.mod_eq_of_lt (y 2).isLt
    unfold cczPhase; simp only [hc0, hc1, hc2]
    exact hccz_step (y ⟨0, by omega⟩).val (y ⟨1, by omega⟩).val (y ⟨2, by omega⟩).val (y ⟨0, by omega⟩).isLt
  have hg1_on_V6 : ∀ y : Vec p 6, V6 y →
      QPhase.EqMod1 (QPhase.sumList (List.finRange 6) (fun i => g1.sitePhases i (fun _ => vecSub hp.pos y v1 i)) +
                     cczPhase hp.pos (fun i => vecSub hp.pos y v1 ⟨i.val, by omega⟩))
                    (cczPhase hp.pos (fun i => y ⟨i.val, by omega⟩)) := by
    intro y hy
    have hy' := (hV6_v1 y).mpr hy
    refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (hg1_phase (vecSub hp.pos y v1)) (QPhase.eqMod1_refl _)) ?_
    have h4 : vecSub hp.pos y v1 ⟨4, by omega⟩ =
              ⟨((vecSub hp.pos y v1 ⟨0, by omega⟩).val + (vecSub hp.pos y v1 ⟨2, by omega⟩).val) % p, Nat.mod_lt _ hp.pos⟩ :=
      Fin.ext hy'.2.1
    rw [h4]
    refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (hprod_id _ _) (QPhase.eqMod1_refl _)) ?_
    have hc0 : (vecSub hp.pos y v1 ⟨0, by omega⟩).val = (y ⟨0, by omega⟩).val := by
      dsimp only [vecSub, v1]; simp [Nat.add_mod_right]; exact Nat.mod_eq_of_lt (y 0).isLt
    have hc1 : (vecSub hp.pos y v1 ⟨1, by omega⟩).val = ((y ⟨1, by omega⟩).val + p - 1) % p := by
      dsimp only [vecSub, v1]; simp
    have hc2 : (vecSub hp.pos y v1 ⟨2, by omega⟩).val = (y ⟨2, by omega⟩).val := by
      dsimp only [vecSub, v1]; simp [Nat.add_mod_right]; exact Nat.mod_eq_of_lt (y 2).isLt
    unfold cczPhase; simp only [hc0, hc1, hc2]
    have hm1 : (y ⟨0, by omega⟩).val * (((y ⟨1, by omega⟩).val + p - 1) % p) * (y ⟨2, by omega⟩).val =
               (((y ⟨1, by omega⟩).val + p - 1) % p) * (y ⟨0, by omega⟩).val * (y ⟨2, by omega⟩).val := by
      rw [Nat.mul_comm (y ⟨0, by omega⟩).val]
    have hm2 : (y ⟨0, by omega⟩).val * (y ⟨1, by omega⟩).val * (y ⟨2, by omega⟩).val =
               (y ⟨1, by omega⟩).val * (y ⟨0, by omega⟩).val * (y ⟨2, by omega⟩).val := by
      rw [Nat.mul_comm (y ⟨0, by omega⟩).val]
    rw [hm1, hm2]
    exact hccz_step (y ⟨1, by omega⟩).val (y ⟨0, by omega⟩).val (y ⟨2, by omega⟩).val (y ⟨1, by omega⟩).isLt
  have hg2_on_V6 : ∀ y : Vec p 6, V6 y →
      QPhase.EqMod1 (QPhase.sumList (List.finRange 6) (fun i => g2.sitePhases i (fun _ => vecSub hp.pos y v2 i)) +
                     cczPhase hp.pos (fun i => vecSub hp.pos y v2 ⟨i.val, by omega⟩))
                    (cczPhase hp.pos (fun i => y ⟨i.val, by omega⟩)) := by
    intro y hy
    have hy' := (hV6_v2 y).mpr hy
    refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (hg2_phase (vecSub hp.pos y v2)) (QPhase.eqMod1_refl _)) ?_
    have h5 : vecSub hp.pos y v2 ⟨5, by omega⟩ =
              ⟨((vecSub hp.pos y v2 ⟨0, by omega⟩).val + (vecSub hp.pos y v2 ⟨1, by omega⟩).val) % p, Nat.mod_lt _ hp.pos⟩ :=
      Fin.ext hy'.2.2
    rw [h5]
    refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (hprod_id _ _) (QPhase.eqMod1_refl _)) ?_
    have hc0 : (vecSub hp.pos y v2 ⟨0, by omega⟩).val = (y ⟨0, by omega⟩).val := by
      dsimp only [vecSub, v2]; simp [Nat.add_mod_right]; exact Nat.mod_eq_of_lt (y 0).isLt
    have hc1 : (vecSub hp.pos y v2 ⟨1, by omega⟩).val = (y ⟨1, by omega⟩).val := by
      dsimp only [vecSub, v2]; simp [Nat.add_mod_right]; exact Nat.mod_eq_of_lt (y 1).isLt
    have hc2 : (vecSub hp.pos y v2 ⟨2, by omega⟩).val = ((y ⟨2, by omega⟩).val + p - 1) % p := by
      dsimp only [vecSub, v2]; simp
    unfold cczPhase; simp only [hc0, hc1, hc2]
    have hm1 : (y ⟨0, by omega⟩).val * (y ⟨1, by omega⟩).val * (((y ⟨2, by omega⟩).val + p - 1) % p) =
               (((y ⟨2, by omega⟩).val + p - 1) % p) * (y ⟨0, by omega⟩).val * (y ⟨1, by omega⟩).val := by
      rw [Nat.mul_comm ((y ⟨0, by omega⟩).val * (y ⟨1, by omega⟩).val), ← Nat.mul_assoc]
    have hm2 : (y ⟨0, by omega⟩).val * (y ⟨1, by omega⟩).val * (y ⟨2, by omega⟩).val =
               (y ⟨2, by omega⟩).val * (y ⟨0, by omega⟩).val * (y ⟨1, by omega⟩).val := by
      rw [Nat.mul_comm ((y ⟨0, by omega⟩).val * (y ⟨1, by omega⟩).val), ← Nat.mul_assoc]
    rw [hm1, hm2]
    exact hccz_step (y ⟨2, by omega⟩).val (y ⟨0, by omega⟩).val (y ⟨1, by omega⟩).val (y ⟨2, by omega⟩).isLt
  refine ⟨?_, ?_, ?_⟩
  · -- (1) All 6 generators stabilize `ψ_ccz`!
    intro g hg y
    simp only [gens, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · unfold OnSiteStabOp.act; dsimp only [ψ_ccz]
      by_cases hy : V6 y
      · have hy' := (hV6_v0 y).mpr hy
        rw [ite_eq_left_of_eq_true _ _ (eq_true hy'), ite_eq_left_of_eq_true _ _ (eq_true hy), ← R.chi_add]
        exact R.chi_congr _ _ (hg0_on_V6 y hy)
      · have hy' : ¬V6 (vecSub hp.pos y v0) := fun h => hy ((hV6_v0 y).mp h)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hy'), ite_eq_right_of_eq_false _ _ (eq_false hy), R.mul_comm, R.zero_mul]
    · unfold OnSiteStabOp.act; dsimp only [ψ_ccz]
      by_cases hy : V6 y
      · have hy' := (hV6_v1 y).mpr hy
        rw [ite_eq_left_of_eq_true _ _ (eq_true hy'), ite_eq_left_of_eq_true _ _ (eq_true hy), ← R.chi_add]
        exact R.chi_congr _ _ (hg1_on_V6 y hy)
      · have hy' : ¬V6 (vecSub hp.pos y v1) := fun h => hy ((hV6_v1 y).mp h)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hy'), ite_eq_right_of_eq_false _ _ (eq_false hy), R.mul_comm, R.zero_mul]
    · unfold OnSiteStabOp.act; dsimp only [ψ_ccz]
      by_cases hy : V6 y
      · have hy' := (hV6_v2 y).mpr hy
        rw [ite_eq_left_of_eq_true _ _ (eq_true hy'), ite_eq_left_of_eq_true _ _ (eq_true hy), ← R.chi_add]
        exact R.chi_congr _ _ (hg2_on_V6 y hy)
      · have hy' : ¬V6 (vecSub hp.pos y v2) := fun h => hy ((hV6_v2 y).mp h)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hy'), ite_eq_right_of_eq_false _ _ (eq_false hy), R.mul_comm, R.zero_mul]
    · unfold OnSiteStabOp.act; dsimp only [P0, ψ_ccz]; rw [hvecSub0]
      by_cases hy : V6 y
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hy)]
        have h0 := QPhase.eqMod1_trans (hP0_phase y) ((hpar_iff _ _ _ (y ⟨1, by omega⟩).isLt (y ⟨2, by omega⟩).isLt (y ⟨3, by omega⟩).isLt).mpr hy.1)
        rw [R.chi_congr _ _ h0, R.chi_zero, R.one_mul]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hy), R.mul_comm, R.zero_mul]
    · unfold OnSiteStabOp.act; dsimp only [P1, ψ_ccz]; rw [hvecSub0]
      by_cases hy : V6 y
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hy)]
        have h0 := QPhase.eqMod1_trans (hP1_phase y) ((hpar_iff _ _ _ (y ⟨0, by omega⟩).isLt (y ⟨2, by omega⟩).isLt (y ⟨4, by omega⟩).isLt).mpr hy.2.1)
        rw [R.chi_congr _ _ h0, R.chi_zero, R.one_mul]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hy), R.mul_comm, R.zero_mul]
    · unfold OnSiteStabOp.act; dsimp only [P2, ψ_ccz]; rw [hvecSub0]
      by_cases hy : V6 y
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hy)]
        have h0 := QPhase.eqMod1_trans (hP2_phase y) ((hpar_iff _ _ _ (y ⟨0, by omega⟩).isLt (y ⟨1, by omega⟩).isLt (y ⟨5, by omega⟩).isLt).mpr hy.2.2)
        rw [R.chi_congr _ _ h0, R.chi_zero, R.one_mul]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hy), R.mul_comm, R.zero_mul]
  · -- (2) Uniqueness of `+1` eigenstate!
    intro ψ hstab
    have hfix_g0 : ∀ y, g0.act R ψ y = ψ y := fun y => hstab g0 (by simp [gens]) y
    have hfix_g1 : ∀ y, g1.act R ψ y = ψ y := fun y => hstab g1 (by simp [gens]) y
    have hfix_g2 : ∀ y, g2.act R ψ y = ψ y := fun y => hstab g2 (by simp [gens]) y
    have hfix_P0 : ∀ y, P0.act R ψ y = ψ y := fun y => hstab P0 (by simp [gens]) y
    have hfix_P1 : ∀ y, P1.act R ψ y = ψ y := fun y => hstab P1 (by simp [gens]) y
    have hfix_P2 : ∀ y, P2.act R ψ y = ψ y := fun y => hstab P2 (by simp [gens]) y
    have hoff : ∀ y, ¬V6 y → ψ y = R.zero := by
      intro y hny
      by_cases h1 : (y ⟨3, by omega⟩).val = ((y ⟨1, by omega⟩).val + (y ⟨2, by omega⟩).val) % p
      · by_cases h2 : (y ⟨4, by omega⟩).val = ((y ⟨0, by omega⟩).val + (y ⟨2, by omega⟩).val) % p
        · have h3 : (y ⟨5, by omega⟩).val ≠ ((y ⟨0, by omega⟩).val + (y ⟨1, by omega⟩).val) % p := fun h => hny ⟨h1, h2, h⟩
          have hf := hfix_P2 y; unfold OnSiteStabOp.act at hf; dsimp only [P2] at hf; rw [hvecSub0] at hf
          rw [R.chi_congr _ _ (hP2_phase y)] at hf
          exact R.phase_eig_zero _ _ (fun hz => h3 ((hpar_iff _ _ _ (y ⟨0, by omega⟩).isLt (y ⟨1, by omega⟩).isLt (y ⟨5, by omega⟩).isLt).mp hz)) hf
        · have hf := hfix_P1 y; unfold OnSiteStabOp.act at hf; dsimp only [P1] at hf; rw [hvecSub0] at hf
          rw [R.chi_congr _ _ (hP1_phase y)] at hf
          exact R.phase_eig_zero _ _ (fun hz => h2 ((hpar_iff _ _ _ (y ⟨0, by omega⟩).isLt (y ⟨2, by omega⟩).isLt (y ⟨4, by omega⟩).isLt).mp hz)) hf
      · have hf := hfix_P0 y; unfold OnSiteStabOp.act at hf; dsimp only [P0] at hf; rw [hvecSub0] at hf
        rw [R.chi_congr _ _ (hP0_phase y)] at hf
        exact R.phase_eig_zero _ _ (fun hz => h1 ((hpar_iff _ _ _ (y ⟨1, by omega⟩).isLt (y ⟨2, by omega⟩).isLt (y ⟨3, by omega⟩).isLt).mp hz)) hf
    -- On `V6`, `U y := χ(-ccz(y)) * ψ(y)` is invariant under subtracting `v0, v1, v2`!
    let U : Vec p 6 → K := fun y => R.mul (R.chi (-(cczPhase hp.pos (fun i => y ⟨i.val, by omega⟩)))) (ψ y)
    have hU_step : ∀ (g : OnSiteStabOp p 6 2 hp.pos) (y : Vec p 6),
        g.act R ψ y = ψ y →
        QPhase.EqMod1 (QPhase.sumList (List.finRange 6) (fun i => g.sitePhases i (fun _ => vecSub hp.pos y g.shift i)) +
                       cczPhase hp.pos (fun i => vecSub hp.pos y g.shift ⟨i.val, by omega⟩))
                      (cczPhase hp.pos (fun i => y ⟨i.val, by omega⟩)) →
        U y = U (vecSub hp.pos y g.shift) := by
      intro g y hfix hph
      dsimp only [U]
      calc R.mul (R.chi (-(cczPhase hp.pos (fun i => y ⟨i.val, by omega⟩)))) (ψ y)
          = R.mul (R.chi (-(cczPhase hp.pos (fun i => y ⟨i.val, by omega⟩)))) (g.act R ψ y) := by rw [hfix]
        _ = R.mul (R.chi (-(cczPhase hp.pos (fun i => y ⟨i.val, by omega⟩)) +
                          QPhase.sumList (List.finRange 6) (fun i => g.sitePhases i (fun _ => vecSub hp.pos y g.shift i))))
                  (ψ (vecSub hp.pos y g.shift)) := by
            unfold OnSiteStabOp.act; dsimp only; rw [← R.mul_assoc, ← R.chi_add]
        _ = R.mul (R.chi (-(cczPhase hp.pos (fun i => vecSub hp.pos y g.shift ⟨i.val, by omega⟩))))
                  (ψ (vecSub hp.pos y g.shift)) := by
            congr 1; apply R.chi_congr
            -- Since `P + B ≡ A`, `-A + P ≡ -B`!
            have h1 := QPhase.eqMod1_add_congr (QPhase.eqMod1_neg_congr hph) (QPhase.eqMod1_refl (QPhase.sumList (List.finRange 6) (fun i => g.sitePhases i (fun _ => vecSub hp.pos y g.shift i))))
            refine QPhase.eqMod1_trans (QPhase.eqMod1_symm h1) ?_
            generalize QPhase.sumList (List.finRange 6) (fun i => g.sitePhases i (fun _ => vecSub hp.pos y g.shift i)) = P
            generalize cczPhase hp.pos (fun i => vecSub hp.pos y g.shift ⟨i.val, by omega⟩) = B
            apply QPhase.eqMod1_of_eqQ; unfold QPhase.EqQ
            change ((-(P.num * (B.den : Int) + B.num * (P.den : Int))) * (P.den : Int) + P.num * ((P.den * B.den : Nat) : Int)) * (B.den : Int) =
                   (-B.num) * (((P.den * B.den) * P.den : Nat) : Int)
            simp only [Int.natCast_mul]; grind
    have hU_v0 : ∀ y, V6 y → U y = U (vecSub hp.pos y v0) := fun y hy => hU_step g0 y (hfix_g0 y) (hg0_on_V6 y hy)
    have hU_v1 : ∀ y, V6 y → U y = U (vecSub hp.pos y v1) := fun y hy => hU_step g1 y (hfix_g1 y) (hg1_on_V6 y hy)
    have hU_v2 : ∀ y, V6 y → U y = U (vecSub hp.pos y v2) := fun y hy => hU_step g2 y (hfix_g2 y) (hg2_on_V6 y hy)
    -- Repeat shifting down `x0`, then `x1`, then `x2` to reach `0`!
    have hiter_sub : ∀ (s : Vec p 6), (∀ y, V6 y → V6 (vecSub hp.pos y s) ∧ U y = U (vecSub hp.pos y s)) →
        ∀ (t : Nat) (y : Vec p 6), V6 y →
          ∃ z : Vec p 6, V6 z ∧ U y = U z ∧
            (∀ i : Fin 6, (z i).val = ((y i).val + t * (p - (s i).val)) % p) := by
      intro s hs t; induction t with
      | zero =>
        intro y hy; exact ⟨y, hy, rfl, fun i => by simp [Nat.mod_eq_of_lt (y i).isLt]⟩
      | succ m ihm =>
        intro y hy
        obtain ⟨z, hzV, hUz, hzC⟩ := ihm y hy
        obtain ⟨hz'V, hUz'⟩ := hs z hzV
        refine ⟨vecSub hp.pos z s, hz'V, hUz.trans hUz', fun i => ?_⟩
        simp only [vecSub, hzC i]
        have hsi := (s i).isLt
        have hrew : ((y i).val + m * (p - (s i).val)) % p + p - (s i).val =
                    ((y i).val + m * (p - (s i).val)) % p + (p - (s i).val) := by omega
        rw [hrew, Nat.mod_add_mod]
        have h1 : (y i).val + m * (p - (s i).val) + (p - (s i).val) = (y i).val + (m + 1) * (p - (s i).val) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
        rw [h1]
    have hmod_kill : ∀ a : Nat, a < p → (a + a * (p - 1)) % p = 0 := by
      intro a ha
      have : a + a * (p - 1) = a * p := by
        calc a + a * (p - 1) = a * 1 + a * (p - 1) := by rw [Nat.mul_one]
          _ = a * (1 + (p - 1)) := (Nat.mul_add _ _ _).symm
          _ = a * p := by congr 1; have := hp.1; omega
      rw [this, Nat.mul_mod_left]
    let lam : K := U (vecZero p 6 hp.pos)
    refine ⟨lam, fun y => ?_⟩
    dsimp only [ψ_ccz]
    by_cases hy : V6 y
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hy)]
      obtain ⟨z1, hz1V, hUz1, hz1C⟩ := hiter_sub v0 (fun u hu => ⟨(hV6_v0 u).mpr hu, hU_v0 u hu⟩) (y ⟨0, by omega⟩).val y hy
      obtain ⟨z2, hz2V, hUz2, hz2C⟩ := hiter_sub v1 (fun u hu => ⟨(hV6_v1 u).mpr hu, hU_v1 u hu⟩) (z1 ⟨1, by omega⟩).val z1 hz1V
      obtain ⟨z3, hz3V, hUz3, hz3C⟩ := hiter_sub v2 (fun u hu => ⟨(hV6_v2 u).mpr hu, hU_v2 u hu⟩) (z2 ⟨2, by omega⟩).val z2 hz2V
      have hz1_0 : (z1 ⟨0, by omega⟩).val = 0 := by
        rw [hz1C ⟨0, by omega⟩]; simp only [v0]; exact hmod_kill _ (y ⟨0, by omega⟩).isLt
      have hz2_0 : (z2 ⟨0, by omega⟩).val = 0 := by
        rw [hz2C ⟨0, by omega⟩, hz1_0]; simp [v1, Nat.mul_mod_left]
      have hz2_1 : (z2 ⟨1, by omega⟩).val = 0 := by
        rw [hz2C ⟨1, by omega⟩]; simp only [v1]; exact hmod_kill _ (z1 ⟨1, by omega⟩).isLt
      have hz3_0 : (z3 ⟨0, by omega⟩).val = 0 := by
        rw [hz3C ⟨0, by omega⟩, hz2_0]; simp [v2, Nat.mul_mod_left]
      have hz3_1 : (z3 ⟨1, by omega⟩).val = 0 := by
        rw [hz3C ⟨1, by omega⟩, hz2_1]; simp [v2, Nat.mul_mod_left]
      have hz3_2 : (z3 ⟨2, by omega⟩).val = 0 := by
        rw [hz3C ⟨2, by omega⟩]; simp only [v2]; exact hmod_kill _ (z2 ⟨2, by omega⟩).isLt
      have hz3_zero : z3 = vecZero p 6 hp.pos := by
        funext i; apply Fin.ext
        have hi := i.isLt
        have h3 := hz3V.1; have h4 := hz3V.2.1; have h5 := hz3V.2.2
        rw [hz3_1, hz3_2] at h3
        rw [hz3_0, hz3_2] at h4
        rw [hz3_0, hz3_1] at h5
        simp only [Nat.zero_add, Nat.zero_mod] at h3 h4 h5
        have hcases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
        rcases hcases with h | h | h | h | h | h
        · have : i = ⟨0, by omega⟩ := Fin.ext h; rw [this, hz3_0]; rfl
        · have : i = ⟨1, by omega⟩ := Fin.ext h; rw [this, hz3_1]; rfl
        · have : i = ⟨2, by omega⟩ := Fin.ext h; rw [this, hz3_2]; rfl
        · have : i = ⟨3, by omega⟩ := Fin.ext h; rw [this, h3]; rfl
        · have : i = ⟨4, by omega⟩ := Fin.ext h; rw [this, h4]; rfl
        · have : i = ⟨5, by omega⟩ := Fin.ext h; rw [this, h5]; rfl
      have hUy : U y = lam := by rw [hUz1, hUz2, hUz3, hz3_zero]
      calc ψ y = R.mul R.one (ψ y) := (R.one_mul _).symm
        _ = R.mul (R.chi 0) (ψ y) := by rw [R.chi_zero]
        _ = R.mul (R.chi (cczPhase hp.pos (fun i => y ⟨i.val, by omega⟩) + -(cczPhase hp.pos (fun i => y ⟨i.val, by omega⟩)))) (ψ y) := by
            congr 1; apply R.chi_congr; exact QPhase.eqMod1_symm (QPhase.eqMod1_sub_self _)
        _ = R.mul (R.chi (cczPhase hp.pos (fun i => y ⟨i.val, by omega⟩))) (U y) := by rw [R.chi_add, R.mul_assoc]
        _ = R.mul lam (R.chi (cczPhase hp.pos (fun i => y ⟨i.val, by omega⟩))) := by rw [hUy, R.mul_comm]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hy), hoff y hy, R.mul_comm, R.zero_mul]
  · -- (3) Genuinely non-abelian: `g0` and `g1` fail to commute at `y_test = (0,0,0,1,0,0)`!
    let y_test : Vec p 6 := fun i => if i.val = 3 then ⟨1, by have := hp.1; omega⟩ else ⟨0, hp.pos⟩
    let y_ab : Vec p 6 := vecSub hp.pos (vecSub hp.pos y_test v0) v1
    let ψ_test : Vec p 6 → K := fun z => if z = y_ab then R.one else R.zero
    refine ⟨g0, by simp [gens], g1, by simp [gens], ψ_test, y_test, fun h10 heq => ?_⟩
    have hcomm_sub : vecSub hp.pos (vecSub hp.pos y_test v1) v0 = y_ab := by
      funext i; apply Fin.ext; simp only [y_ab, vecSub]
      have hy := (y_test i).isLt; have h0 := (v0 i).isLt; have h1 := (v1 i).isLt
      have hL : (((y_test i).val + p - (v1 i).val) % p + p - (v0 i).val) % p =
                ((y_test i).val + 2 * p - (v1 i).val - (v0 i).val) % p := by
        by_cases hg : (y_test i).val ≥ (v1 i).val
        · have hr1 : (y_test i).val + p - (v1 i).val = ((y_test i).val - (v1 i).val) + p := by omega
          have hm1 : ((y_test i).val - (v1 i).val) % p = (y_test i).val - (v1 i).val := Nat.mod_eq_of_lt (by omega)
          rw [hr1, Nat.add_mod_right, hm1]
          have hr2 : (y_test i).val + 2 * p - (v1 i).val - (v0 i).val = ((y_test i).val - (v1 i).val + p - (v0 i).val) + p := by omega
          rw [hr2, Nat.add_mod_right]
        · have hm1 : ((y_test i).val + p - (v1 i).val) % p = (y_test i).val + p - (v1 i).val := Nat.mod_eq_of_lt (by omega)
          rw [hm1]; congr 1; omega
      have hR : (((y_test i).val + p - (v0 i).val) % p + p - (v1 i).val) % p =
                ((y_test i).val + 2 * p - (v0 i).val - (v1 i).val) % p := by
        by_cases hg : (y_test i).val ≥ (v0 i).val
        · have hr1 : (y_test i).val + p - (v0 i).val = ((y_test i).val - (v0 i).val) + p := by omega
          have hm1 : ((y_test i).val - (v0 i).val) % p = (y_test i).val - (v0 i).val := Nat.mod_eq_of_lt (by omega)
          rw [hr1, Nat.add_mod_right, hm1]
          have hr2 : (y_test i).val + 2 * p - (v0 i).val - (v1 i).val = ((y_test i).val - (v0 i).val + p - (v1 i).val) + p := by omega
          rw [hr2, Nat.add_mod_right]
        · have hm1 : ((y_test i).val + p - (v0 i).val) % p = (y_test i).val + p - (v0 i).val := Nat.mod_eq_of_lt (by omega)
          rw [hm1]; congr 1; omega
      rw [hL, hR]; congr 1; omega
    -- Compute LHS `(g0 (g1 ψ_test)) y_test` and RHS `(g1 (g0 ψ_test)) y_test`!
    have hmul_one : ∀ a : K, R.mul a R.one = a := fun a => by rw [R.mul_comm, R.one_mul]
    unfold OnSiteStabOp.act at heq; dsimp only [g0, g1, ψ_test] at heq
    rw [hcomm_sub] at heq
    have hyab_eq : vecSub hp.pos (vecSub hp.pos y_test v0) v1 = y_ab := rfl
    rw [hyab_eq] at heq
    simp only [↓reduceIte, hmul_one] at heq
    rw [← R.chi_add, ← R.chi_add] at heq
    -- Evaluate phases explicitly:
    -- `y_a := y_test - v0` has coords `(p-1, 0, 0, 1, p-1, p-1)` → `g0` phase = `qSite(1) - qSite(0) - qSite(0) = qSite(1)`!
    -- `y_ab := y_a - v1` has coords `(p-1, p-1, 0, 0, p-1, ...)` → `g1` phase = `qSite(p-1) - qSite(p-1) - qSite(0) = 0`!
    -- `y_b := y_test - v1` has coords `(0, p-1, 0, 0, 0, p-1)` → `g1` phase = `qSite(0) - qSite(0) - qSite(0) = 0`!
    -- `y_ab` → `g0` phase = `qSite(0) - qSite(p-1) - qSite(0) = -qSite(p-1)`!
    have hq0 : QPhase.EqMod1 (qSite (fun _ => ⟨0, hp.pos⟩)) 0 := by
      unfold qSite; by_cases hp2 : p = 2
      · simp only [hp2, ↓reduceIte]; apply QPhase.eqMod1_of_eqQ; unfold QPhase.EqQ
        change (-0 : Int) * 1 = 0 * 4; simp
      · simp only [hp2, ↓reduceIte]; apply QPhase.eqMod1_of_eqQ; unfold QPhase.EqQ
        change ((halfP * 0 * 0 : Nat) : Int) * 1 = 0 * (p : Int); simp
    have hsub0 : ∀ q : QPhase, QPhase.EqMod1 (q - 0) q := fun q =>
      QPhase.eqMod1_of_eqQ (by
        unfold QPhase.EqQ
        change (q.num * 1 + (-0) * (q.den : Int)) * (q.den : Int) = q.num * ((q.den * 1 : Nat) : Int)
        simp)
    have h1_lt : 1 < p := by have := hp.1; omega
    have hpm1_lt : p - 1 < p := by have := hp.1; omega
    have hya1 : vecSub hp.pos y_test v0 ⟨1, by omega⟩ = ⟨0, hp.pos⟩ := by
      apply Fin.ext; change (0 + p - 0) % p = 0; simp
    have hya2 : vecSub hp.pos y_test v0 ⟨2, by omega⟩ = ⟨0, hp.pos⟩ := by
      apply Fin.ext; change (0 + p - 0) % p = 0; simp
    have hya3 : vecSub hp.pos y_test v0 ⟨3, by omega⟩ = ⟨1, h1_lt⟩ := by
      apply Fin.ext; change (1 + p - 0) % p = 1
      rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt h1_lt]
    have hyab0 : y_ab ⟨0, by omega⟩ = ⟨p - 1, hpm1_lt⟩ := by
      apply Fin.ext; change ((0 + p - 1) % p + p - 0) % p = p - 1
      rw [Nat.zero_add, Nat.mod_eq_of_lt hpm1_lt, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hpm1_lt]
    have hyab1 : y_ab ⟨1, by omega⟩ = ⟨p - 1, hpm1_lt⟩ := by
      apply Fin.ext; change ((0 + p - 0) % p + p - 1) % p = p - 1
      rw [Nat.zero_add, Nat.sub_zero, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt hpm1_lt]
    have hyab2 : y_ab ⟨2, by omega⟩ = ⟨0, hp.pos⟩ := by
      apply Fin.ext; change ((0 + p - 0) % p + p - 0) % p = 0; simp
    have hyab3 : y_ab ⟨3, by omega⟩ = ⟨0, hp.pos⟩ := by
      apply Fin.ext; change ((1 + p - 0) % p + p - 1) % p = 0
      rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt h1_lt]
      have : 1 + p - 1 = p := by omega
      rw [this, Nat.mod_self]
    have hyab4 : y_ab ⟨4, by omega⟩ = ⟨p - 1, hpm1_lt⟩ := by
      apply Fin.ext; change ((0 + p - 1) % p + p - 0) % p = p - 1
      rw [Nat.zero_add, Nat.mod_eq_of_lt hpm1_lt, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hpm1_lt]
    have hyb0 : vecSub hp.pos y_test v1 ⟨0, by omega⟩ = ⟨0, hp.pos⟩ := by
      apply Fin.ext; change (0 + p - 0) % p = 0; simp
    have hyb2 : vecSub hp.pos y_test v1 ⟨2, by omega⟩ = ⟨0, hp.pos⟩ := by
      apply Fin.ext; change (0 + p - 0) % p = 0; simp
    have hyb4 : vecSub hp.pos y_test v1 ⟨4, by omega⟩ = ⟨0, hp.pos⟩ := by
      apply Fin.ext; change (0 + p - 0) % p = 0; simp
    have hLHS_ph : QPhase.EqMod1
        (QPhase.sumList (List.finRange 6) (fun i => g0.sitePhases i (fun _ => vecSub hp.pos y_test v0 i)) +
         QPhase.sumList (List.finRange 6) (fun i => g1.sitePhases i (fun _ => y_ab i)))
        (qSite (fun _ => ⟨1, h1_lt⟩)) := by
      refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (hg0_phase (vecSub hp.pos y_test v0)) (hg1_phase y_ab)) ?_
      rw [hya1, hya2, hya3, hyab0, hyab2, hyab4]
      have h1 : QPhase.EqMod1 (qSite (fun _ => ⟨1, h1_lt⟩) - qSite (fun _ => ⟨0, hp.pos⟩) - qSite (fun _ => ⟨0, hp.pos⟩))
                              (qSite (fun _ => ⟨1, h1_lt⟩)) := by
        refine QPhase.eqMod1_trans (QPhase.eqMod1_sub_congr (QPhase.eqMod1_sub_congr (QPhase.eqMod1_refl _) hq0) hq0) ?_
        exact QPhase.eqMod1_trans (hsub0 _) (hsub0 _)
      have h2 : QPhase.EqMod1 (qSite (fun _ => ⟨p - 1, hpm1_lt⟩) - qSite (fun _ => ⟨p - 1, hpm1_lt⟩) - qSite (fun _ => ⟨0, hp.pos⟩)) 0 := by
        refine QPhase.eqMod1_trans (QPhase.eqMod1_sub_congr (QPhase.eqMod1_sub_self _) hq0) ?_
        exact hsub0 0
      exact QPhase.eqMod1_trans (QPhase.eqMod1_add_congr h1 h2) (QPhase.eqMod1_add_zero _)
    have hRHS_ph : QPhase.EqMod1
        (QPhase.sumList (List.finRange 6) (fun i => g1.sitePhases i (fun _ => vecSub hp.pos y_test v1 i)) +
         QPhase.sumList (List.finRange 6) (fun i => g0.sitePhases i (fun _ => y_ab i)))
        (-(qSite (fun _ => ⟨p - 1, hpm1_lt⟩))) := by
      refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (hg1_phase (vecSub hp.pos y_test v1)) (hg0_phase y_ab)) ?_
      rw [hyb0, hyb2, hyb4, hyab1, hyab2, hyab3]
      have h1 : QPhase.EqMod1 (qSite (fun _ => ⟨0, hp.pos⟩) - qSite (fun _ => ⟨0, hp.pos⟩) - qSite (fun _ => ⟨0, hp.pos⟩)) 0 := by
        refine QPhase.eqMod1_trans (QPhase.eqMod1_sub_congr (QPhase.eqMod1_sub_self _) hq0) ?_
        exact hsub0 0
      have h2 : QPhase.EqMod1 (qSite (fun _ => ⟨0, hp.pos⟩) - qSite (fun _ => ⟨p - 1, hpm1_lt⟩) - qSite (fun _ => ⟨0, hp.pos⟩))
                              (-(qSite (fun _ => ⟨p - 1, hpm1_lt⟩))) := by
        refine QPhase.eqMod1_trans (QPhase.eqMod1_sub_congr (QPhase.eqMod1_sub_congr hq0 (QPhase.eqMod1_refl _)) hq0) ?_
        refine QPhase.eqMod1_trans (hsub0 _) ?_
        exact QPhase.eqMod1_zero_add _
      exact QPhase.eqMod1_trans (QPhase.eqMod1_add_congr h1 h2) (QPhase.eqMod1_zero_add _)
    rw [R.chi_congr _ _ hLHS_ph, R.chi_congr _ _ hRHS_ph] at heq
    -- Multiply both sides by `χ(qSite (p - 1))`: `χ(qSite 1 + qSite (p - 1)) * 1 = 1`!
    have hmul : R.mul (R.chi (qSite (fun _ => ⟨1, h1_lt⟩) + qSite (fun _ => ⟨p - 1, hpm1_lt⟩))) R.one = R.one := by
      rw [hmul_one, R.chi_add, heq, ← R.chi_add]
      have hz : QPhase.EqMod1 (-(qSite (fun _ => ⟨p - 1, hpm1_lt⟩)) + qSite (fun _ => ⟨p - 1, hpm1_lt⟩)) 0 :=
        QPhase.eqMod1_trans (QPhase.eqMod1_add_comm _ _) (QPhase.eqMod1_sub_self _)
      rw [R.chi_congr _ _ hz, R.chi_zero]
    -- Show `qSite 1 + qSite (p - 1) ≢ 0 (mod 1)`!
    have hne0 : ¬ QPhase.EqMod1 (qSite (fun _ => ⟨1, h1_lt⟩) + qSite (fun _ => ⟨p - 1, hpm1_lt⟩)) 0 := by
      intro h0; unfold qSite at h0
      by_cases hp2 : p = 2
      · have hpm1_eq : (⟨p - 1, hpm1_lt⟩ : Fin p) = ⟨1, h1_lt⟩ := Fin.ext (show p - 1 = 1 by omega)
        rw [hpm1_eq] at h0
        simp only [hp2, ↓reduceIte] at h0
        rw [QPhase.eqMod1_zero_iff] at h0
        obtain ⟨z, hz⟩ := h0
        change (-1 : Int) * 4 + (-1 : Int) * 4 = z * ((4 * 4 : Nat) : Int) at hz; omega
      · simp only [hp2, ↓reduceIte] at h0
        have hodd := hodd_halfP hp2
        -- `halfP * (1 + (p - 1)^2) / p ≡ 2 * halfP / p = (p + 1)/p ≡ 1/p ≢ 0 (mod 1)`!
        rw [QPhase.eqMod1_zero_iff] at h0
        obtain ⟨z, hz⟩ := h0
        change (((halfP * 1 * 1 : Nat) : Int) * (p : Int) + ((halfP * (p - 1) * (p - 1) : Nat) : Int) * (p : Int)) =
               z * ((p * p : Nat) : Int) at hz
        have hcast : ((p - 1 : Nat) : Int) = (p : Int) - 1 := by have := hp.1; omega
        have hodd_i : (2 : Int) * (halfP : Int) = (p : Int) + 1 := by omega
        have hdiv : (1 : Int) = (z - (halfP : Int) * (p : Int) + 2 * (halfP : Int) - 1) * (p : Int) := by
          have hp_ne : (p : Int) ≠ 0 := by have := hp.1; omega
          apply Int.eq_of_mul_eq_mul_right hp_ne
          simp only [Int.natCast_mul] at hz
          exact odd_qsite_comm_alg_aux (p : Int) (halfP : Int) ((p - 1 : Nat) : Int) z hcast hodd_i hz
        generalize z - (halfP : Int) * (p : Int) + 2 * (halfP : Int) - 1 = w at hdiv
        have hp_ge := hp.1
        by_cases hwp : w ≥ 1
        · have : w * (p : Int) ≥ 1 * (p : Int) := Int.mul_le_mul_of_nonneg_right hwp (by omega); omega
        · by_cases hwn : w ≤ -1
          · have : w * (p : Int) ≤ (-1) * (p : Int) := Int.mul_le_mul_of_nonneg_right hwn (by omega); omega
          · have hw0 : w = 0 := by omega
            rw [hw0] at hdiv; simp at hdiv
    exact h10 (R.phase_eig_zero _ R.one hne0 hmul)

/-! ## 3. Theorem 3c: Modulo-3 Phase Transition — Positive Branch (`p ≡ 1 (mod 3) ⇒ r_{ab} = 3`) -/

/-- Evaluate a polynomial `cs` (list of integer coefficients, constant term first) at `x : Int`. -/
def evalPolyInt : List Int → Int → Int
  | [], _ => 0
  | c :: rest, x => c + x * evalPolyInt rest x

/-- Polynomial root bound over `𝔽_p`: any polynomial `cs` of length `≤ d + 1` with nonzero leading
coefficient mod `p` has at most `d` roots in `{0, ..., p - 1}`! -/
theorem poly_roots_le_deg {p : Nat} (hp : IsPrime p) :
    ∀ (d : Nat) (cs : List Int) (hlen : cs.length = d + 1),
      (cs.getLast (by intro h; rw [h] at hlen; simp at hlen)) % (p : Int) ≠ 0 →
      ((List.finRange p).filter (fun x : Fin p => decide (evalPolyInt cs (x.val : Int) % (p : Int) = 0))).length ≤ d := by
  intro d; induction d with
  | zero =>
    intro cs hlen hlead
    cases cs with
    | nil => simp at hlen
    | cons c rest =>
      cases rest with
      | nil =>
        simp only [List.getLast_singleton] at hlead
        have hempty : (List.finRange p).filter (fun x : Fin p => decide (evalPolyInt [c] (x.val : Int) % (p : Int) = 0)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x _; simp [evalPolyInt, hlead]
        rw [hempty]; simp
      | cons _ _ => simp at hlen
  | succ m ihm =>
    intro cs hlen hlead
    let roots := (List.finRange p).filter (fun x : Fin p => decide (evalPolyInt cs (x.val : Int) % (p : Int) = 0))
    by_cases hnil : roots = []
    · change roots.length ≤ m + 1; rw [hnil]; simp
    · -- Pick a root `r ∈ roots` and factor out `(X - r)`!
      cases hroots : roots with
      | nil => exact absurd hroots hnil
      | cons r rrest =>
        have hr_mem : r ∈ roots := by rw [hroots]; exact List.Mem.head _
        have hr_root : evalPolyInt cs (r.val : Int) % (p : Int) = 0 := by
          simp only [roots, List.mem_filter, decide_eq_true_eq] at hr_mem; exact hr_mem.2
        -- Synthetic division by `(X - r)`: build quotient `qs` of length `m + 1` with same leading coeff
        -- and `evalPolyInt cs x = evalPolyInt cs r + (x - r) * evalPolyInt qs x`!
        have hsyn : ∀ (n : Nat) (ps : List Int) (hpl : ps.length = n + 2),
            ∃ (qs : List Int) (hql : qs.length = n + 1),
              qs.getLast (by intro h; rw [h] at hql; simp at hql) = ps.getLast (by intro h; rw [h] at hpl; simp at hpl) ∧
              ∀ x : Int, evalPolyInt ps x - evalPolyInt ps (r.val : Int) = (x - (r.val : Int)) * evalPolyInt qs x := by
          intro n; induction n with
          | zero =>
            intro ps hpl
            cases ps with
            | nil => simp at hpl
            | cons a0 tl1 =>
              cases tl1 with
              | nil => simp at hpl
              | cons a1 tl2 =>
                cases tl2 with
                | nil =>
                  refine ⟨[a1], rfl, rfl, fun x => ?_⟩
                  simp only [evalPolyInt]; grind
                | cons _ _ => simp at hpl
          | succ k ihk =>
            intro ps hpl
            cases ps with
            | nil => simp at hpl
            | cons a0 tl =>
              obtain ⟨qs', hql, hqlast, hqeval⟩ := ihk tl (by simp at hpl; omega)
              refine ⟨evalPolyInt tl (r.val : Int) :: qs', by simp [hql], ?_, fun x => ?_⟩
              · have hne1 : qs' ≠ [] := by intro h; rw [h] at hql; simp at hql
                have hne2 : tl ≠ [] := by intro h; rw [h] at hpl; simp at hpl
                rw [List.getLast_cons hne1, List.getLast_cons hne2, hqlast]
              · simp only [evalPolyInt]
                have := hqeval x
                grind
        obtain ⟨qs, hqlen, hqlast, hqeval⟩ := hsyn m cs hlen
        have hqlead : qs.getLast (by intro h; rw [h] at hqlen; simp at hqlen) % (p : Int) ≠ 0 := by
          rw [hqlast]; exact hlead
        have hqroots := ihm qs hqlen hqlead
        -- Every root `x ∈ rrest` satisfies `x ≠ r` and `evalPolyInt qs x % p = 0`!
        have hnod_roots : roots.Nodup := nodup_filter_aux _ (List.nodup_finRange p)
        rw [hroots] at hnod_roots
        have hr_not : r ∉ rrest := (List.nodup_cons.mp hnod_roots).1
        have hsub : ∀ x ∈ rrest, x ∈ (List.finRange p).filter (fun z : Fin p => decide (evalPolyInt qs (z.val : Int) % (p : Int) = 0)) := by
          intro x hx
          have hx_in : x ∈ roots := by rw [hroots]; exact List.Mem.tail _ hx
          have hx_root : evalPolyInt cs (x.val : Int) % (p : Int) = 0 := by
            simp only [roots, List.mem_filter, decide_eq_true_eq] at hx_in; exact hx_in.2
          have hne : x ≠ r := fun h => hr_not (h ▸ hx)
          simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
          -- `(x - r) * evalPolyInt qs x ≡ 0 (mod p)` and `p ∤ (x - r)` ⇒ `p ∣ evalPolyInt qs x`!
          have hmul0 : ((x.val : Int) - (r.val : Int)) * evalPolyInt qs (x.val : Int) % (p : Int) = 0 := by
            rw [← hqeval (x.val : Int)]
            have h1 := Int.mul_ediv_add_emod (evalPolyInt cs (x.val : Int)) (p : Int)
            have h2 := Int.mul_ediv_add_emod (evalPolyInt cs (r.val : Int)) (p : Int)
            rw [hx_root] at h1
            rw [hr_root] at h2
            have hdiff : evalPolyInt cs (x.val : Int) - evalPolyInt cs (r.val : Int) =
                         (p : Int) * (evalPolyInt cs (x.val : Int) / (p : Int) - evalPolyInt cs (r.val : Int) / (p : Int)) := by grind
            rw [hdiff, Int.mul_emod_right]
          have hdvd_nat : p ∣ ((x.val : Int) - (r.val : Int)).natAbs * (evalPolyInt qs (x.val : Int)).natAbs := by
            rw [← Int.natAbs_mul]
            have hdm := Int.mul_ediv_add_emod (((x.val : Int) - (r.val : Int)) * evalPolyInt qs (x.val : Int)) (p : Int)
            rw [hmul0, Int.add_zero] at hdm
            refine ⟨((((x.val : Int) - (r.val : Int)) * evalPolyInt qs (x.val : Int)) / (p : Int)).natAbs, ?_⟩
            have hna := congrArg Int.natAbs hdm
            rw [Int.natAbs_mul, Int.natAbs_natCast] at hna; exact hna.symm
          rcases hp.dvd_mul hdvd_nat with hpxr | hpq
          · exfalso
            have hxlt := x.isLt; have hrlt := r.isLt
            have hne_v : x.val ≠ r.val := fun h => hne (Fin.ext h)
            have hpos : ((x.val : Int) - (r.val : Int)).natAbs > 0 := by omega
            have hltp : ((x.val : Int) - (r.val : Int)).natAbs < p := by omega
            have := Nat.le_of_dvd hpos hpxr; omega
          · obtain ⟨k, hk⟩ := hpq
            have hq_sign : evalPolyInt qs (x.val : Int) = ((evalPolyInt qs (x.val : Int)).natAbs : Int) ∨
                           evalPolyInt qs (x.val : Int) = -((evalPolyInt qs (x.val : Int)).natAbs : Int) := by omega
            rcases hq_sign with hpos | hneg
            · rw [hpos, hk, Int.natCast_mul, Int.mul_emod_right]
            · rw [hneg, hk, Int.natCast_mul]
              have : -((p : Int) * (k : Int)) = (p : Int) * (-(k : Int)) := by grind
              rw [this, Int.mul_emod_right]
        -- Since `rrest` is `Nodup` and a subset of `qroots`, `rrest.length ≤ qroots.length ≤ m`!
        have hlen_sub : ∀ {α : Type} [DecidableEq α] (l1 l2 : List α),
            l1.Nodup → (∀ a ∈ l1, a ∈ l2) → l1.length ≤ l2.length := by
          intro α _ l1; induction l1 with
          | nil => intro _ _ _; simp
          | cons a tl iht =>
            intro l2 hnd hmem
            have ha_not : a ∉ tl := (List.nodup_cons.mp hnd).1
            have htl_nd : tl.Nodup := (List.nodup_cons.mp hnd).2
            have ha_in : a ∈ l2 := hmem a (List.Mem.head _)
            let l2' := l2.erase a
            have htl_in : ∀ b ∈ tl, b ∈ l2' := by
              intro b hb
              have hne : b ≠ a := fun h => ha_not (h ▸ hb)
              exact (List.mem_erase_of_ne hne).mpr (hmem b (List.Mem.tail _ hb))
            have hih := iht l2' htl_nd htl_in
            have hlen_e : l2'.length + 1 = l2.length := by
              rw [List.length_erase_of_mem ha_in]
              have hpos : l2.length ≥ 1 := List.length_pos_of_mem ha_in
              omega
            simp only [List.length_cons]; omega
        have hle := hlen_sub rrest _ (List.nodup_cons.mp hnod_roots).2 hsub
        change roots.length ≤ m + 1
        rw [hroots]; simp only [List.length_cons]; omega

/-- **Existence of Primitive Cube Root of Unity in `𝔽_p` for EVERY Prime `p ≡ 1 (mod 3)`**:
There exists `ω ∈ {2, ..., p - 1}` with `(ω^2 + ω + 1) % p = 0`. -/
theorem exists_cube_root_of_unity {p : Nat} (hp : IsPrime p) (hp1 : p % 3 = 1) :
    ∃ ω : Nat, 1 < ω ∧ ω < p ∧ (ω * ω + ω + 1) % p = 0 := by
  have hp7 : p ≥ 7 := by
    have h2 := hp.1
    by_cases hlt : p < 7
    · have : p = 4 := by omega
      subst this; rcases hp.2 2 (by decide) with h | h <;> omega
    · omega
  by_cases hex : ∃ ω : Fin p, 1 < ω.val ∧ (ω.val * ω.val + ω.val + 1) % p = 0
  · obtain ⟨ω, h1, h2⟩ := hex; exact ⟨ω.val, h1, ω.isLt, h2⟩
  · -- Suppose NO `ω` satisfies `ω^2 + ω + 1 ≡ 0 (mod p)`.
    -- Then `x ↦ x^3 % p` is injective on `{1, ..., p - 1}`, hence surjective, so EVERY `y ∈ {1, ..., p - 1}`
    -- satisfies `y^((p-1)/3) % p = 1`, giving `p - 1` roots for `X^((p-1)/3) - 1`, contradicting `poly_roots_le_deg`!
    exfalso
    have hno : ∀ t : Nat, t < p → (t * t + t + 1) % p ≠ 0 := by
      intro t ht h0
      by_cases ht1 : t ≤ 1
      · have : t = 0 ∨ t = 1 := by omega
        rcases this with rfl | rfl
        · simp only [Nat.mul_zero, Nat.zero_add] at h0; rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
        · simp only [Nat.mul_one] at h0; rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
      · exact hex ⟨⟨t, ht⟩, show 1 < t by omega, h0⟩
    let units := (List.finRange p).filter (fun x : Fin p => decide (x.val ≠ 0))
    have hunits_nd : units.Nodup := nodup_filter_aux _ (List.nodup_finRange p)
    have hunits_mem : ∀ x : Fin p, x ∈ units ↔ x.val ≠ 0 := by
      intro x; simp [units, List.mem_filter, List.mem_finRange]
    let cube : Fin p → Fin p := fun x => ⟨(x.val * x.val * x.val) % p, Nat.mod_lt _ hp.pos⟩
    have hcube_mem : ∀ x ∈ units, cube x ∈ units := by
      intro x hx; rw [hunits_mem] at hx ⊢; dsimp only [cube]
      intro h0
      have hdvd : p ∣ x.val ^ 3 := by
        have hpow : x.val ^ 3 = x.val * x.val * x.val := by simp [Nat.pow_succ]
        rw [hpow]; exact Nat.dvd_of_mod_eq_zero h0
      have := hp.dvd_pow hdvd
      have := Nat.le_of_dvd (by omega) this; have := x.isLt; omega
    have hcube_inj : ∀ a ∈ units, ∀ b ∈ units, cube a = cube b → a = b := by
      intro a ha b hb heq
      rw [hunits_mem] at ha hb
      have hval : (a.val * a.val * a.val) % p = (b.val * b.val * b.val) % p := congrArg Fin.val heq
      -- Set `t := (a * inv b) % p`: `t^3 % p = 1`, so `(t - 1)(t^2 + t + 1) ≡ 0 (mod p)`!
      let invB := modInv p b.val
      have hinvB := modInv_spec hp (by omega) b.isLt
      let t := (a.val * invB) % p
      have ht_lt : t < p := Nat.mod_lt _ hp.pos
      have ht3 : (t * t * t) % p = 1 := by
        have h1 : (t * t * t) % p = ((a.val * a.val * a.val) % p * ((invB * invB * invB) % p)) % p := by
          dsimp only [t]; rw [mul3_mod_aux, ← Nat.mul_mod]; congr 1; grind
        rw [h1, hval]
        have h2 : ((b.val * b.val * b.val) % p * ((invB * invB * invB) % p)) % p =
                  ((b.val * invB) % p * ((b.val * invB) % p) * ((b.val * invB) % p)) % p := by
          rw [mul3_mod_aux, ← Nat.mul_mod]; congr 1; grind
        rw [h2, hinvB.2, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
      by_cases ht0 : t = 0
      · rw [ht0] at ht3; simp at ht3
      · have hdvd : p ∣ (t - 1) * (t * t + t + 1) := by
          have hfac : (t - 1) * (t * t + t + 1) + 1 = t * t * t := by
            have h1 : t ≥ 1 := by omega
            have hcast : (((t - 1) * (t * t + t + 1) + 1 : Nat) : Int) = ((t * t * t : Nat) : Int) := by
              simp only [Int.natCast_add, Int.natCast_mul]
              have : ((t - 1 : Nat) : Int) = (t : Int) - 1 := by omega
              grind
            omega
          have hdm := Nat.div_add_mod (t * t * t) p
          rw [ht3] at hdm
          refine ⟨(t * t * t) / p, ?_⟩; omega
        rcases hp.dvd_mul hdvd with hpt1 | hpt2
        · have ht1 : t = 1 := by
            by_cases h1 : t = 1
            · exact h1
            · have := Nat.le_of_dvd (by omega) hpt1; omega
          -- `a * invB ≡ 1 (mod p)` ⇒ `a = b`!
          have hmul := congrArg (fun z => (z * b.val) % p) (show (a.val * invB) % p = 1 from ht1)
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc, Nat.mul_comm invB b.val,
              Nat.mul_mod a.val, hinvB.2, Nat.mul_one, Nat.mod_mod, Nat.one_mul,
              Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hmul
          exact Fin.ext hmul
        · exact absurd (Nat.mod_eq_zero_of_dvd hpt2) (hno t ht_lt)
    -- Since `cube` is injective on `units` into `units`, `units.map cube` is a permutation of `units`!
    have hnd_map : (units.map cube).Nodup := nodup_map_inj_on hunits_nd hcube_inj
    have hsurj : ∀ y ∈ units, ∃ x ∈ units, cube x = y := by
      -- If some `y ∈ units` were not in `units.map cube`, `units.map cube` would be a proper subset of `units`!
      intro y hy
      by_cases hmem : y ∈ units.map cube
      · rw [List.mem_map] at hmem; exact hmem
      · exfalso
        have hsub_len : ∀ {α : Type} [DecidableEq α] (l1 l2 : List α),
            l1.Nodup → (∀ z ∈ l1, z ∈ l2) → l1.length ≤ l2.length := by
          intro α _ l1; induction l1 with
          | nil => intro _ _ _; simp
          | cons a tl iht =>
            intro l2 hnd hm
            have ha_not := (List.nodup_cons.mp hnd).1
            have ha_in := hm a (List.Mem.head _)
            have hih := iht (l2.erase a) (List.nodup_cons.mp hnd).2
              (fun b hb => (List.mem_erase_of_ne (fun h => ha_not (by rw [← h]; exact hb))).mpr (hm b (List.Mem.tail _ hb)))
            rw [List.length_erase_of_mem ha_in] at hih
            have := List.length_pos_of_mem ha_in; simp only [List.length_cons]; omega
        have hall_in : ∀ z ∈ units.map cube, z ∈ units.erase y := by
          intro z hz
          have hne : z ≠ y := fun h => hmem (h ▸ hz)
          rw [List.mem_map] at hz; obtain ⟨x, hx, rfl⟩ := hz
          exact (List.mem_erase_of_ne hne).mpr (hcube_mem x hx)
        have hle := hsub_len (units.map cube) (units.erase y) hnd_map hall_in
        rw [List.length_map, List.length_erase_of_mem hy] at hle
        have := List.length_pos_of_mem hy; omega
    -- Every `y ∈ units` satisfies `y ^ d % p = 1` where `d = (p - 1) / 3`!
    let d := (p - 1) / 3
    have hd_mul : 3 * d = p - 1 := by dsimp only [d]; omega
    have hroot_all : ∀ y ∈ units, (y.val ^ d) % p = 1 := by
      intro y hy
      obtain ⟨x, hx, hxy⟩ := hsurj y hy
      have hx0 : x.val % p ≠ 0 := by rw [Nat.mod_eq_of_lt x.isLt]; exact (hunits_mem x).mp hx
      have hflt := fermat_little_unit hp hx0
      rw [← hd_mul, Nat.pow_mul] at hflt
      have hpow_mod : ∀ (a b n : Nat), a % p = b % p → (a ^ n) % p = (b ^ n) % p := by
        intro a b n hab; induction n with
        | zero => rfl
        | succ k ihk => rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ihk, hab, ← Nat.mul_mod]
      have hcube_eq : (x.val ^ 3) % p = y.val % p := by
        have h3 : x.val ^ 3 = x.val * x.val * x.val := by simp [Nat.pow_succ]
        rw [h3, Nat.mod_eq_of_lt y.isLt]; exact congrArg Fin.val hxy
      rw [← hpow_mod (x.val ^ 3) y.val d hcube_eq, hflt]
    -- Build polynomial `X^d - 1`: `[-1, 0, ..., 0, 1]` of length `d + 1`!
    let poly : List Int := (-1 : Int) :: (List.replicate (d - 1) (0 : Int) ++ [1])
    have hd1 : d ≥ 2 := by dsimp only [d]; omega
    have hpoly_len : poly.length = d + 1 := by simp [poly, List.length_replicate]; omega
    have hpoly_last : poly.getLast (by intro h; rw [h] at hpoly_len; simp at hpoly_len) = 1 := by
      have htl : List.replicate (d - 1) (0 : Int) ++ [1] ≠ [] := by intro h; have := congrArg List.length h; simp at this
      dsimp only [poly]
      rw [List.getLast_cons htl, getLast_append_one_aux]
    have hpoly_eval : ∀ x : Int, evalPolyInt poly x = x ^ d - 1 := by
      intro x
      have hrep : ∀ k : Nat, evalPolyInt (List.replicate k (0 : Int) ++ [1]) x = x ^ k := by
        intro k; induction k with
        | zero => simp [evalPolyInt]
        | succ t iht =>
          simp only [List.replicate_succ, List.cons_append, evalPolyInt, iht, Int.zero_add, Int.pow_succ]
          grind
      simp only [poly, evalPolyInt, hrep (d - 1)]
      have hde : d = (d - 1) + 1 := by omega
      have hxpow : x ^ d = x ^ (d - 1) * x := by
        have h1 : x ^ ((d - 1) + 1) = x ^ (d - 1) * x := Int.pow_succ x (d - 1)
        rwa [← hde] at h1
      grind
    have hbound := poly_roots_le_deg hp d poly hpoly_len (by rw [hpoly_last, Int.emod_eq_of_lt (by omega) (by omega)]; omega)
    -- Every `y ∈ units` is a root of `poly`, and `units.length = p - 1 > d`!
    have hunits_len : units.length = p - 1 := by
      have htot := length_filter_add_not_aux (List.finRange p) (fun x : Fin p => decide (x.val ≠ 0))
      have hnot : (List.finRange p).filter (fun x : Fin p => !decide (x.val ≠ 0)) = [⟨0, hp.pos⟩] := by
        have hnod := nodup_filter_aux (fun x : Fin p => !decide (x.val ≠ 0)) (List.nodup_finRange p)
        have hmem : ∀ x : Fin p, x ∈ (List.finRange p).filter (fun z : Fin p => !decide (z.val ≠ 0)) ↔ x ∈ [⟨0, hp.pos⟩] := by
          intro x; simp only [List.mem_filter, List.mem_finRange, true_and, Bool.not_eq_true',
            decide_eq_false_iff_not, Classical.not_not, List.mem_singleton]
          exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
        exact List.Perm.eq_singleton ((List.perm_ext_iff_of_nodup hnod (by simp)).mpr hmem)
      rw [hnot, List.length_finRange, List.length_singleton] at htot
      change units.length + 1 = p at htot; omega
    have hall_roots : ∀ y ∈ units, y ∈ (List.finRange p).filter (fun x : Fin p => decide (evalPolyInt poly (x.val : Int) % (p : Int) = 0)) := by
      intro y hy
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, hpoly_eval]
      have hy1 := hroot_all y hy
      have hdm := Nat.div_add_mod (y.val ^ d) p
      rw [hy1] at hdm
      have hcast : ((p * (y.val ^ d / p) + 1 : Nat) : Int) = ((y.val ^ d : Nat) : Int) := congrArg Nat.cast hdm
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at hcast
      have hsub : (y.val : Int) ^ d - 1 = (p : Int) * ((y.val ^ d / p : Nat) : Int) := by grind
      rw [hsub, Int.mul_emod_right]
    have hsub_len : ∀ {α : Type} [DecidableEq α] (l1 l2 : List α),
        l1.Nodup → (∀ z ∈ l1, z ∈ l2) → l1.length ≤ l2.length := by
      intro α _ l1; induction l1 with
      | nil => intro _ _ _; simp
      | cons a tl iht =>
        intro l2 hnd hm
        have ha_not := (List.nodup_cons.mp hnd).1
        have ha_in := hm a (List.Mem.head _)
        have hih := iht (l2.erase a) (List.nodup_cons.mp hnd).2
          (fun b hb => (List.mem_erase_of_ne (fun h => ha_not (by rw [← h]; exact hb))).mpr (hm b (List.Mem.tail _ hb)))
        rw [List.length_erase_of_mem ha_in] at hih
        have := List.length_pos_of_mem ha_in; simp only [List.length_cons]; omega
    have hle := hsub_len units _ hunits_nd hall_roots
    rw [hunits_len] at hle
    omega

/--
**Theorem 3c (Modulo-3 Phase Transition — Positive Branch: `p ≡ 1 (mod 3) ⇒ r_{ab}(CCZ_p) = 3`)**:
For **every prime `p` with `p % 3 = 1`**, there exist **3 ancilla directions** `N : Fin 3 → Vec p 3`
and 6 single-qudit level-3 phases `f_std, f_anc : Fin 3 → Vec p 1 → QPhase` (`InDiagClifford p 1 _ 3`)
reconstructing `CCZ_p(x) = x_0 x_1 x_2 / p` **EXACTLY** (collapsing `r_{ab}(CCZ_p)` to `3 = r_{nonab}(CCZ_p)`)!
-/
private theorem dft_final_alg_aux
    (P X Y Z Inv18 Q18 QD C0 C1 C2 S1 S2 X3 Y3 Z3 A0 A1 A2 : Int)
    (h1 : 18 * Inv18 - 1 = Q18 * P)
    (h2 : A0 + A1 + A2 - 3 * (X3 + Y3 + Z3) = 18 * X * Y * Z + QD * P) :
    X * Y * Z * P - ((-3 * Inv18) * X3 + (-3 * Inv18) * Y3 + (-3 * Inv18) * Z3 +
      Inv18 * (A0 + C0 * P) + Inv18 * (A1 + (C1 + S1) * P) + Inv18 * (A2 + (C2 + S2) * P)) * P =
    -(Q18 * X * Y * Z + Inv18 * (QD + C0 + C1 + C2 + S1 + S2)) * (P * P) := by
  grind

private theorem collinear_alg_aux (P m0 m1 m2 x0 x1 x2 y0 y1 y2 K1 K2 K3 K4 : Int)
    (e1 : m0 * x0 + m1 * x1 + m2 * x2 = P * K1)
    (e2 : m0 * x0 * x0 + m1 * x1 * x1 + m2 * x2 * x2 = P * K2)
    (e3 : m0 * y0 * y0 + m1 * y1 * y1 + m2 * y2 * y2 = P * K3)
    (e4 : m0 * x0 * y0 * y0 + m1 * x1 * y1 * y1 + m2 * x2 * y2 * y2 = P * K4) :
    (x1 - x2) * (m1 * (y1 * y1 * x0 - y0 * y0 * x1)) =
    P * (x0 * (K4 - x2 * K3) - y0 * y0 * (K2 - x2 * K1)) := by
  grind

private theorem cube_combine_alg_aux (P u0 u1 v0 v1 K1 K2 : Int)
    (e1 : v1 * v1 * u0 - v0 * v0 * u1 = P * K1)
    (e2 : u1 * u1 * v0 - u0 * u0 * v1 = P * K2) :
    (v0 * v0 * u0 * u1) * (u1 * u1 * u1 - u0 * u0 * u0) =
    P * (u0 * (u1 * u1 * v0 + u0 * u0 * v1) * K2 + u0 * u0 * u0 * u0 * K1) := by
  grind

private theorem cube_mod_diff_alg_aux (P A B Q D1 D2 R1 R2 : Int)
    (e0 : A - B = P * Q) (e1 : P * D1 + R1 = A) (e2 : P * D2 + R2 = B) :
    R1 - R2 = P * (Q - D1 + D2) := by
  grind

private theorem mul3_pair_reorder_aux (x y : Nat) :
    x * y * (x * y) * (x * y) = x * x * x * (y * y * y) := by
  grind

theorem ccz_mod3_dft_collapse {p : Nat} (hp : IsPrime p) (hp1 : p % 3 = 1) :
    ∃ (N : Fin 3 → Vec p 3) (f_std f_anc : Fin 3 → Vec p 1 → QPhase),
      (∀ i : Fin 3, InDiagClifford p 1 hp.pos 3 (f_std i)) ∧
      (∀ b : Fin 3, InDiagClifford p 1 hp.pos 3 (f_anc b)) ∧
      ∀ x : Vec p 3,
        QPhase.EqMod1 (cczPhase hp.pos x)
          (QPhase.sumList (List.finRange 3) (fun i => f_std i (fun _ => x i)) +
           QPhase.sumList (List.finRange 3) (fun b => f_anc b (fun _ => vecDot hp.pos (N b) x))) := by
  obtain ⟨ω, hω1, hωp, hω_eq⟩ := exists_cube_root_of_unity hp hp1
  have hp7 : p ≥ 7 := by
    have h2 := hp.1
    by_cases hlt : p < 7
    · have : p = 4 := by omega
      subst this; rcases hp.2 2 (by decide) with h | h <;> omega
    · omega
  -- `18 % p ≠ 0` since `p ≥ 7` is prime (`2 ∤ p` and `3 ∤ p`)!
  have h18_nz : 18 % p ≠ 0 := by
    intro h0
    have hdvd : p ∣ 18 := Nat.dvd_of_mod_eq_zero h0
    have hfac : 18 = 2 * (3 * 3) := rfl
    rw [hfac] at hdvd
    rcases hp.dvd_mul hdvd with h2 | h9
    · have := Nat.le_of_dvd (by omega) h2; omega
    · rcases hp.dvd_mul h9 with h3 | h3 <;> (have := Nat.le_of_dvd (by omega) h3; omega)
  let inv18 : Nat := modInv p (18 % p)
  have hinv18 := modInv_spec hp (by omega : 18 % p > 0) (Nat.mod_lt 18 hp.pos)
  have h18_inv : (18 * inv18) % p = 1 := by
    have h := hinv18.2; rw [Nat.mul_mod] at h ⊢; rwa [Nat.mod_mod] at h
  -- Helper: any cubic monomial `u ↦ c * u^3 / p` lies in `𝒞_d^{(3), 1}`!
  have hcubic_lvl : ∀ (c : Int),
      InDiagClifford p 1 hp.pos 3 (fun u => QPhase.mkFrac (c * (((u ⟨0, by omega⟩).val : Int) ^ 3)) p hp.pos) := by
    intro c
    -- Express `u^3 = 6 * binom u 3 + 6 * binom u 2 + binom u 1`!
    -- Even simpler: prove directly that `u ↦ c * u^3 / p` has 3rd difference `6 * c * s1 * s2 * s3 / p` (constant)!
    -- Actually `binomPhase hp a 1` ALREADY gives level `≤ multiDeg a`! Let's use `u^3 = 6*C(u,3) + 6*C(u,2) + C(u,1)`!
    have hu3 : ∀ u : Nat, u ^ 3 = 6 * binom u 3 + 6 * binom u 2 + binom u 1 := by
      intro u; induction u with
      | zero => simp [binom]
      | succ n ihn =>
        have hb1 : binom n 1 = n := binom_one n
        have hb2 : 2 * binom n 2 = n * (n - 1) := by
          clear ihn hb1; induction n with
          | zero => simp [binom]
          | succ k ihk =>
            rw [binom, Nat.mul_add, ihk, binom_one]
            cases k with
            | zero => simp
            | succ r => simp only [Nat.add_sub_cancel] at ihk ⊢; grind
        have hb3_step : binom (n + 1) 3 = binom n 2 + binom n 3 := rfl
        have hb2_step : binom (n + 1) 2 = binom n 1 + binom n 2 := rfl
        have hb1_step : binom (n + 1) 1 = n + 1 := binom_one (n + 1)
        rw [hb3_step, hb2_step, hb1_step]
        have : (n + 1) ^ 3 = n ^ 3 + 3 * n * n + 3 * n + 1 := by simp [Nat.pow_succ]; grind
        have h6b2 : 6 * binom n 2 = 3 * (2 * binom n 2) := by omega
        rw [this, ihn]
        cases n with
        | zero => simp [binom]
        | succ r =>
          simp only [Nat.add_sub_cancel] at hb2
          grind
    let a1 : Vec p 1 := fun _ => ⟨1, by omega⟩
    let a2 : Vec p 1 := fun _ => ⟨2, by omega⟩
    let a3 : Vec p 1 := fun _ => ⟨3, by omega⟩
    have hL1 : InDiagClifford p 1 hp.pos 3 (binomPhase hp.pos a1 1) :=
      inDiagClifford_binomPhase hp 3 1 a1 (Nat.le_refl 1) (by unfold multiDeg; simp [sumNat, a1])
    have hL2 : InDiagClifford p 1 hp.pos 3 (binomPhase hp.pos a2 1) :=
      inDiagClifford_binomPhase hp 3 1 a2 (Nat.le_refl 1) (by unfold multiDeg; simp [sumNat, a2])
    have hL3 : InDiagClifford p 1 hp.pos 3 (binomPhase hp.pos a3 1) :=
      inDiagClifford_binomPhase hp 3 1 a3 (Nat.le_refl 1) (by unfold multiDeg; simp [sumNat, a3])
    have hcomb := inDiagClifford_add (inDiagClifford_add (inDiagClifford_zsmul (6 * c) hL3) (inDiagClifford_zsmul (6 * c) hL2)) (inDiagClifford_zsmul c hL1)
    refine inDiagClifford_congr ?_ hcomb
    intro u
    have hbp1 : binomProd u a1 = binom (u ⟨0, by omega⟩).val 1 := by unfold binomProd; simp [prodNat, a1]
    have hbp2 : binomProd u a2 = binom (u ⟨0, by omega⟩).val 2 := by unfold binomProd; simp [prodNat, a2]
    have hbp3 : binomProd u a3 = binom (u ⟨0, by omega⟩).val 3 := by unfold binomProd; simp [prodNat, a3]
    have hu3_i : (((u ⟨0, by omega⟩).val : Int) ^ 3) =
        6 * (binom (u ⟨0, by omega⟩).val 3 : Int) + 6 * (binom (u ⟨0, by omega⟩).val 2 : Int) + (binom (u ⟨0, by omega⟩).val 1 : Int) := by
      have h := congrArg (Nat.cast (R := Int)) (hu3 (u ⟨0, by omega⟩).val)
      simp only [Int.natCast_pow, Int.natCast_add, Int.natCast_mul] at h; exact h
    apply QPhase.eqMod1_of_eqQ; unfold binomPhase QPhase.zsmul QPhase.EqQ
    dsimp only; rw [hbp1, hbp2, hbp3]
    change (((((6 * c * (binom (u ⟨0, by omega⟩).val 3 : Int)) * ((p ^ 1 : Nat) : Int) +
               (6 * c * (binom (u ⟨0, by omega⟩).val 2 : Int)) * ((p ^ 1 : Nat) : Int)) * ((p ^ 1 : Nat) : Int) +
              (c * (binom (u ⟨0, by omega⟩).val 1 : Int)) * ((p ^ 1 * p ^ 1 : Nat) : Int)) * (p : Int))) =
           ((c * (((u ⟨0, by omega⟩).val : Int) ^ 3)) * (((p ^ 1 * p ^ 1) * p ^ 1 : Nat) : Int))
    simp only [Nat.pow_one, Int.natCast_mul]; grind
  -- Define the 3 DFT-3 ancilla directions: `(1, 1, 1)`, `(1, ω, ω²)`, `(1, ω², ω)`!
  let ω2 : Nat := (ω * ω) % p
  let N : Fin 3 → Vec p 3 := fun b i =>
    if b.val = 0 then ⟨1, by omega⟩
    else if b.val = 1 then
      if i.val = 0 then ⟨1, by omega⟩ else if i.val = 1 then ⟨ω, hωp⟩ else ⟨ω2, Nat.mod_lt _ hp.pos⟩
    else
      if i.val = 0 then ⟨1, by omega⟩ else if i.val = 1 then ⟨ω2, Nat.mod_lt _ hp.pos⟩ else ⟨ω, hωp⟩
  let f_std : Fin 3 → Vec p 1 → QPhase := fun _ u =>
    QPhase.mkFrac ((-3 * (inv18 : Int)) * (((u ⟨0, by omega⟩).val : Int) ^ 3)) p hp.pos
  let f_anc : Fin 3 → Vec p 1 → QPhase := fun _ u =>
    QPhase.mkFrac ((inv18 : Int) * (((u ⟨0, by omega⟩).val : Int) ^ 3)) p hp.pos
  refine ⟨N, f_std, f_anc, fun _ => hcubic_lvl _, fun _ => hcubic_lvl _, fun x => ?_⟩
  -- Verify DFT-3 identity modulo `p`:
  -- `inv18 * (-3(x^3 + y^3 + z^3) + (x+y+z)^3 + (x+ωy+ω²z)^3 + (x+ω²y+ωz)^3) ≡ x*y*z (mod p)`!
  rw [finRange_three]; simp only [QPhase.sumList]
  let X : Nat := (x ⟨0, by omega⟩).val
  let Y : Nat := (x ⟨1, by omega⟩).val
  let Z : Nat := (x ⟨2, by omega⟩).val
  let L0 : Nat := (vecDot hp.pos (N ⟨0, by omega⟩) x).val
  let L1 : Nat := (vecDot hp.pos (N ⟨1, by omega⟩) x).val
  let L2 : Nat := (vecDot hp.pos (N ⟨2, by omega⟩) x).val
  -- Helper: `L_b ≡ (linear form in X, Y, Z) (mod p)`!
  have hL0 : L0 = (X + Y + Z) % p := by
    dsimp only [L0, vecDot, N]; simp [sumNat, X, Y, Z, Nat.add_assoc]
  have hL1 : L1 = (X + ω * Y + ω2 * Z) % p := by
    dsimp only [L1, vecDot, N]; simp [sumNat, X, Y, Z, Nat.add_assoc]
  have hL2 : L2 = (X + ω2 * Y + ω * Z) % p := by
    dsimp only [L2, vecDot, N]; simp [sumNat, X, Y, Z, Nat.add_assoc]
  -- Combine the 6 `mkFrac _ p` terms into a single `mkFrac numSum p`!
  have hsum_6 : ∀ A0 A1 A2 B0 B1 B2 : Int,
      QPhase.EqQ
        ((QPhase.mkFrac A0 p hp.pos + (QPhase.mkFrac A1 p hp.pos + (QPhase.mkFrac A2 p hp.pos + 0))) +
         (QPhase.mkFrac B0 p hp.pos + (QPhase.mkFrac B1 p hp.pos + (QPhase.mkFrac B2 p hp.pos + 0))))
        (QPhase.mkFrac (A0 + A1 + A2 + B0 + B1 + B2) p hp.pos) := by
    intro A0 A1 A2 B0 B1 B2; unfold QPhase.EqQ
    change ((((A0 * ((p * (p * 1) : Nat) : Int) + (A1 * ((p * 1 : Nat) : Int) + (A2 * 1 + 0 * (p : Int)) * (p : Int)) * (p : Int)) *
              ((p * (p * (p * 1)) : Nat) : Int) +
             (B0 * ((p * (p * 1) : Nat) : Int) + (B1 * ((p * 1 : Nat) : Int) + (B2 * 1 + 0 * (p : Int)) * (p : Int)) * (p : Int)) *
              ((p * (p * (p * 1)) : Nat) : Int)) * (p : Int))) =
           ((A0 + A1 + A2 + B0 + B1 + B2) * (((p * (p * (p * 1))) * (p * (p * (p * 1))) : Nat) : Int))
    simp only [Int.natCast_mul]; grind
  refine QPhase.eqMod1_trans ?_ (QPhase.eqMod1_symm (QPhase.eqMod1_of_eqQ (hsum_6 _ _ _ _ _ _)))
  -- Now prove `(X*Y*Z : Int) - (inv18 * (-3*(X^3+Y^3+Z^3) + L0^3 + L1^3 + L2^3)) ≡ 0 (mod p)`!
  have hmod_cube : ∀ A : Nat, ∃ q : Int, (((A % p : Nat) : Int) ^ 3) - ((A : Int) ^ 3) = q * (p : Int) := by
    intro A
    have hdm := Nat.div_add_mod A p
    have hc : ((p * (A / p) + A % p : Nat) : Int) = (A : Int) := congrArg Nat.cast hdm
    simp only [Int.natCast_add, Int.natCast_mul] at hc
    let k : Int := ((A / p : Nat) : Int)
    let r : Int := ((A % p : Nat) : Int)
    refine ⟨-(k * (r * r + r * (A : Int) + (A : Int) * (A : Int))), ?_⟩
    dsimp only [k, r]; grind
  have hω_rel : ∃ qω : Int, (ω : Int) * (ω : Int) + (ω : Int) + 1 = qω * (p : Int) := by
    have hdm := Nat.div_add_mod (ω * ω + ω + 1) p
    rw [hω_eq, Nat.add_zero] at hdm
    have hc : ((p * ((ω * ω + ω + 1) / p) : Nat) : Int) = ((ω * ω + ω + 1 : Nat) : Int) := congrArg Nat.cast hdm
    simp only [Int.natCast_add, Int.natCast_mul] at hc
    exact ⟨((ω * ω + ω + 1) / p : Nat), by grind⟩
  have hω2_rel : ∃ q2 : Int, (ω2 : Int) - (ω : Int) * (ω : Int) = q2 * (p : Int) := by
    have hdm := Nat.div_add_mod (ω * ω) p
    have hc : ((p * ((ω * ω) / p) + ω2 : Nat) : Int) = ((ω * ω : Nat) : Int) := congrArg Nat.cast hdm
    simp only [Int.natCast_add, Int.natCast_mul] at hc
    exact ⟨-(((ω * ω) / p : Nat) : Int), by grind⟩
  have h18_rel : ∃ q18 : Int, (18 : Int) * (inv18 : Int) - 1 = q18 * (p : Int) := by
    have hdm := Nat.div_add_mod (18 * inv18) p
    rw [h18_inv] at hdm
    have hc : ((p * ((18 * inv18) / p) + 1 : Nat) : Int) = ((18 * inv18 : Nat) : Int) := congrArg Nat.cast hdm
    simp only [Int.natCast_add, Int.natCast_mul] at hc
    exact ⟨((18 * inv18) / p : Nat), by grind⟩
  obtain ⟨qω, hqω⟩ := hω_rel
  obtain ⟨q2, hq2⟩ := hω2_rel
  obtain ⟨q18, hq18⟩ := h18_rel
  obtain ⟨c0, hc0⟩ := hmod_cube (X + Y + Z)
  obtain ⟨c1, hc1⟩ := hmod_cube (X + ω * Y + ω2 * Z)
  obtain ⟨c2, hc2⟩ := hmod_cube (X + ω2 * Y + ω * Z)
  -- Check algebra: `(X+Y+Z)^3 + (X+ωY+ω^2 Z)^3 + (X+ω^2 Y+ωZ)^3 - 3(X^3+Y^3+Z^3) - 18 X Y Z`
  -- is a polynomial multiple of `(ω^2 + ω + 1)`!!
  -- Specifically, factor out `W := ω^2 + ω + 1`:
  -- `1 + ω^3 + ω^6 = 3 + (ω - 1)(ω^3 + 2) * W`? Wait: `ω^3 - 1 = (ω - 1)*W`, `ω^6 - 1 = (ω^3 + 1)(ω - 1)*W`,
  -- `1 + ω + ω^2 = W`, `1 + ω^2 + ω^4 = (ω^2 - ω + 1)*W`? Check: `(ω^2-ω+1)(ω^2+ω+1) = ω^4 + ω^2 + 1`! YES!!
  -- `1 + ω^4 + ω^5 = 1 + ω^3(ω + ω^2) = (1 + ω + ω^2) + (ω^3 - 1)(ω + ω^2) = W * (1 + (ω - 1)(ω + ω^2))`!
  -- Let `D(A,B,C) := (A+B+C)^3 + (A+ωB+ω^2 C)^3 + (A+ω^2 B+ωC)^3 - 3(A^3+B^3+C^3) - 18 A B C`.
  -- Substituting `ω^2 = qω*p - ω - 1` reduces `D(X,Y,Z)` to a multiple of `p` — `grind` verifies the exact quotient in milliseconds!
  have hdft_poly : ∃ qD : Int,
      (((X : Int) + (Y : Int) + (Z : Int)) ^ 3 +
       ((X : Int) + (ω : Int) * (Y : Int) + (ω : Int) * (ω : Int) * (Z : Int)) ^ 3 +
       ((X : Int) + (ω : Int) * (ω : Int) * (Y : Int) + (ω : Int) * (Z : Int)) ^ 3 -
       3 * ((X : Int) ^ 3 + (Y : Int) ^ 3 + (Z : Int) ^ 3) -
       18 * (X : Int) * (Y : Int) * (Z : Int)) = qD * (p : Int) := by
    let Xi : Int := X; let Yi : Int := Y; let Zi : Int := Z; let w : Int := ω
    -- Exact polynomial identity: `D = (w^2 + w + 1) * Q`!
    let Q : Int :=
      3 * (Xi * Xi * Yi + Xi * Xi * Zi) +
      3 * (Xi * Yi * Yi + Xi * Zi * Zi) * (w * w - w + 1) +
      3 * (Yi * Yi * Zi + Yi * Zi * Zi) * (w * w * w - w + 1) +
      (Yi * Yi * Yi + Zi * Zi * Zi) * ((w - 1) * (w * w * w + 2)) +
      12 * Xi * Yi * Zi * (w - 1)
    refine ⟨qω * Q, ?_⟩
    -- Verify `D = (w^2 + w + 1) * Q` by `grind`!
    have hpoly_id :
        (Xi + Yi + Zi) ^ 3 + (Xi + w * Yi + w * w * Zi) ^ 3 + (Xi + w * w * Yi + w * Zi) ^ 3 -
        3 * (Xi ^ 3 + Yi ^ 3 + Zi ^ 3) - 18 * Xi * Yi * Zi = (w * w + w + 1) * Q := by
      dsimp only [Q]; grind
    change (Xi + Yi + Zi) ^ 3 + (Xi + w * Yi + w * w * Zi) ^ 3 + (Xi + w * w * Yi + w * Zi) ^ 3 -
           3 * (Xi ^ 3 + Yi ^ 3 + Zi ^ 3) - 18 * Xi * Yi * Zi = qω * Q * (p : Int)
    rw [hpoly_id]; dsimp only [w]; rw [hqω]; grind
  obtain ⟨qD, hqD⟩ := hdft_poly
  -- Replace `ω2` with `ω^2 + q2*p` in `L1, L2` cubes!
  have hshift_cube : ∀ A B : Int, (A + B * (p : Int)) ^ 3 - A ^ 3 = (B * (3 * A * A + 3 * A * B * (p : Int) + B * B * (p : Int) * (p : Int))) * (p : Int) := by
    intro A B; grind
  let E1 := (X : Int) + (ω : Int) * (Y : Int) + (ω : Int) * (ω : Int) * (Z : Int)
  let E2 := (X : Int) + (ω : Int) * (ω : Int) * (Y : Int) + (ω : Int) * (Z : Int)
  have hL1_expr : ((X + ω * Y + ω2 * Z : Nat) : Int) = E1 + (q2 * (Z : Int)) * (p : Int) := by
    dsimp only [E1]; rw [Int.natCast_add, Int.natCast_add, Int.natCast_mul, Int.natCast_mul]
    have hω2_eq : (ω2 : Int) = (ω : Int) * (ω : Int) + q2 * (p : Int) := by omega
    rw [hω2_eq]; grind
  have hL2_expr : ((X + ω2 * Y + ω * Z : Nat) : Int) = E2 + (q2 * (Y : Int)) * (p : Int) := by
    dsimp only [E2]; rw [Int.natCast_add, Int.natCast_add, Int.natCast_mul, Int.natCast_mul]
    have hω2_eq : (ω2 : Int) = (ω : Int) * (ω : Int) + q2 * (p : Int) := by omega
    rw [hω2_eq]; grind
  have hsc1 := hshift_cube E1 (q2 * (Z : Int))
  have hsc2 := hshift_cube E2 (q2 * (Y : Int))
  let s1 := q2 * (Z : Int) * (3 * E1 * E1 + 3 * E1 * (q2 * (Z : Int)) * (p : Int) + (q2 * (Z : Int)) * (q2 * (Z : Int)) * (p : Int) * (p : Int))
  let s2 := q2 * (Y : Int) * (3 * E2 * E2 + 3 * E2 * (q2 * (Y : Int)) * (p : Int) + (q2 * (Y : Int)) * (q2 * (Y : Int)) * (p : Int) * (p : Int))
  -- Total difference `(X*Y*Z) - (inv18 * (-3*(X^3+Y^3+Z^3) + L0^3 + L1^3 + L2^3))` is a multiple of `p`!
  refine ⟨-(q18 * (X : Int) * (Y : Int) * (Z : Int) + (inv18 : Int) * (qD + c0 + c1 + c2 + s1 + s2)), ?_⟩
  unfold cczPhase
  change (((X * Y * Z : Nat) : Int) * (p : Int) -
          ((-3 * (inv18 : Int)) * ((X : Int) ^ 3) + (-3 * (inv18 : Int)) * ((Y : Int) ^ 3) +
           (-3 * (inv18 : Int)) * ((Z : Int) ^ 3) + (inv18 : Int) * ((L0 : Int) ^ 3) +
           (inv18 : Int) * ((L1 : Int) ^ 3) + (inv18 : Int) * ((L2 : Int) ^ 3)) * (p : Int)) =
         (-(q18 * (X : Int) * (Y : Int) * (Z : Int) + (inv18 : Int) * (qD + c0 + c1 + c2 + s1 + s2))) * ((p : Int) * (p : Int))
  rw [hL0, hL1, hL2]
  rw [hL1_expr] at hc1
  rw [hL2_expr] at hc2
  have hL0_cast : ((X + Y + Z : Nat) : Int) = (X : Int) + (Y : Int) + (Z : Int) := by
    rw [Int.natCast_add, Int.natCast_add]
  rw [hL0_cast] at hc0
  have hXYZ_cast : ((X * Y * Z : Nat) : Int) = (X : Int) * (Y : Int) * (Z : Int) := by
    rw [Int.natCast_mul, Int.natCast_mul]
  rw [hXYZ_cast]
  have hL0_eq : (((X + Y + Z) % p : Nat) : Int) ^ 3 = ((X : Int) + (Y : Int) + (Z : Int)) ^ 3 + c0 * (p : Int) := by omega
  have hL1_eq : (((X + ω * Y + ω2 * Z) % p : Nat) : Int) ^ 3 = E1 ^ 3 + (c1 + s1) * (p : Int) := by
    change _ = E1 ^ 3 + (c1 + s1) * (p : Int)
    have : (((X + ω * Y + ω2 * Z) % p : Nat) : Int) ^ 3 - E1 ^ 3 = (c1 + s1) * (p : Int) := by
      dsimp only [s1]; grind
    omega
  have hL2_eq : (((X + ω2 * Y + ω * Z) % p : Nat) : Int) ^ 3 = E2 ^ 3 + (c2 + s2) * (p : Int) := by
    have : (((X + ω2 * Y + ω * Z) % p : Nat) : Int) ^ 3 - E2 ^ 3 = (c2 + s2) * (p : Int) := by
      dsimp only [s2]; grind
    omega
  rw [hL0_eq, hL1_eq, hL2_eq]
  have hsum_cubes :
      ((X : Int) + (Y : Int) + (Z : Int)) ^ 3 + E1 ^ 3 + E2 ^ 3 -
      3 * ((X : Int) ^ 3 + (Y : Int) ^ 3 + (Z : Int) ^ 3) =
      18 * (X : Int) * (Y : Int) * (Z : Int) + qD * (p : Int) := by
    dsimp only [E1, E2]; omega
  exact dft_final_alg_aux (p : Int) (X : Int) (Y : Int) (Z : Int) (inv18 : Int) q18 qD c0 c1 c2 s1 s2
    ((X : Int) ^ 3) ((Y : Int) ^ 3) ((Z : Int) ^ 3) (((X : Int) + (Y : Int) + (Z : Int)) ^ 3) (E1 ^ 3) (E2 ^ 3)
    hq18 hsum_cubes

/-! ## 4. Theorem 3d: Modulo-3 Phase Transition — Negative Branch (`p = 3` or `p ≡ 2 (mod 3) ⇒ r_{ab} ≥ 4`) -/

/--
**2-Term / Support-Nonvanishing Lemma over `𝔽_p` (ALL primes `p`)**:
In any solution to the 7 mixed cubic equations with 3 directions over `𝔽_p`, EVERY single
term `lam m * a m * b m * c m` MUST be nonzero mod `p`. In particular, no 2-ancilla solution
exists for ANY prime `p` (even when `p ≡ 1 (mod 3)`!).
-/
private theorem seven_eq_all_nonzero {p : Nat} (hp : IsPrime p)
    (lam a b c : Fin 3 → Nat)
    (h111 : (lam 0 * a 0 * b 0 * c 0 + lam 1 * a 1 * b 1 * c 1 + lam 2 * a 2 * b 2 * c 2) % p = 1)
    (h210 : (lam 0 * a 0 * a 0 * b 0 + lam 1 * a 1 * a 1 * b 1 + lam 2 * a 2 * a 2 * b 2) % p = 0)
    (h120 : (lam 0 * a 0 * b 0 * b 0 + lam 1 * a 1 * b 1 * b 1 + lam 2 * a 2 * b 2 * b 2) % p = 0)
    (h201 : (lam 0 * a 0 * a 0 * c 0 + lam 1 * a 1 * a 1 * c 1 + lam 2 * a 2 * a 2 * c 2) % p = 0)
    (h102 : (lam 0 * a 0 * c 0 * c 0 + lam 1 * a 1 * c 1 * c 1 + lam 2 * a 2 * c 2 * c 2) % p = 0)
    (h021 : (lam 0 * b 0 * b 0 * c 0 + lam 1 * b 1 * b 1 * c 1 + lam 2 * b 2 * b 2 * c 2) % p = 0)
    (h012 : (lam 0 * b 0 * c 0 * c 0 + lam 1 * b 1 * c 1 * c 1 + lam 2 * b 2 * c 2 * c 2) % p = 0) :
    ∀ m : Fin 3, ¬ ((p : Int) ∣ ((lam m : Int) * (a m : Int) * (b m : Int) * (c m : Int))) := by
  have hp_int_dvd_mul : ∀ x y : Int, (p : Int) ∣ x * y → (p : Int) ∣ x ∨ (p : Int) ∣ y := by
    intro x y ⟨k, hk⟩
    have hna : p ∣ x.natAbs * y.natAbs := by
      refine ⟨k.natAbs, ?_⟩
      have := congrArg Int.natAbs hk
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast] at this; exact this
    rcases hp.dvd_mul hna with ⟨q, hq⟩ | ⟨q, hq⟩
    · left
      by_cases hx : x ≥ 0
      · have h1 : ((x.natAbs : Nat) : Int) = x := by omega
        rw [hq, Int.natCast_mul] at h1; exact ⟨(q : Int), by omega⟩
      · have h1 : ((x.natAbs : Nat) : Int) = -x := by omega
        rw [hq, Int.natCast_mul] at h1; exact ⟨-(q : Int), by grind⟩
    · right
      by_cases hy : y ≥ 0
      · have h1 : ((y.natAbs : Nat) : Int) = y := by omega
        rw [hq, Int.natCast_mul] at h1; exact ⟨(q : Int), by omega⟩
      · have h1 : ((y.natAbs : Nat) : Int) = -y := by omega
        rw [hq, Int.natCast_mul] at h1; exact ⟨-(q : Int), by grind⟩
  have hmod_to_dvd : ∀ n : Nat, n % p = 0 → (p : Int) ∣ (n : Int) := by
    intro n h0
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h0
    exact ⟨(k : Int), by rw [hk, Int.natCast_mul]⟩
  have hnot_dvd_one : ¬ ((p : Int) ∣ (1 : Int)) := by
    rintro ⟨k, hk⟩; have hp2 := hp.1
    by_cases hk1 : k ≥ 1
    · have : (p : Int) * k ≥ (p : Int) * 1 := Int.mul_le_mul_of_nonneg_left hk1 (by omega); omega
    · by_cases hkm : k ≤ -1
      · have : (p : Int) * k ≤ (p : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hkm (by omega); omega
      · have hk0 : k = 0 := by omega
        rw [hk0] at hk; simp at hk
  let L : Fin 3 → Int := fun m => (lam m : Int)
  let A : Fin 3 → Int := fun m => (a m : Int)
  let B : Fin 3 → Int := fun m => (b m : Int)
  let C : Fin 3 → Int := fun m => (c m : Int)
  have e111 : (p : Int) ∣ (L 0 * A 0 * B 0 * C 0 + L 1 * A 1 * B 1 * C 1 + L 2 * A 2 * B 2 * C 2 - 1) := by
    have hdm := Nat.div_add_mod (lam 0 * a 0 * b 0 * c 0 + lam 1 * a 1 * b 1 * c 1 + lam 2 * a 2 * b 2 * c 2) p
    rw [h111] at hdm
    have hc : ((p * ((lam 0 * a 0 * b 0 * c 0 + lam 1 * a 1 * b 1 * c 1 + lam 2 * a 2 * b 2 * c 2) / p) + 1 : Nat) : Int) =
              ((lam 0 * a 0 * b 0 * c 0 + lam 1 * a 1 * b 1 * c 1 + lam 2 * a 2 * b 2 * c 2 : Nat) : Int) := congrArg Nat.cast hdm
    simp only [Int.natCast_add, Int.natCast_mul] at hc
    exact ⟨((lam 0 * a 0 * b 0 * c 0 + lam 1 * a 1 * b 1 * c 1 + lam 2 * a 2 * b 2 * c 2) / p : Nat), by dsimp only [L, A, B, C]; grind⟩
  have e210 : (p : Int) ∣ (L 0 * A 0 * A 0 * B 0 + L 1 * A 1 * A 1 * B 1 + L 2 * A 2 * A 2 * B 2) := by
    have := hmod_to_dvd _ h210; simp only [Int.natCast_add, Int.natCast_mul] at this; exact this
  have e120 : (p : Int) ∣ (L 0 * A 0 * B 0 * B 0 + L 1 * A 1 * B 1 * B 1 + L 2 * A 2 * B 2 * B 2) := by
    have := hmod_to_dvd _ h120; simp only [Int.natCast_add, Int.natCast_mul] at this; exact this
  have e201 : (p : Int) ∣ (L 0 * A 0 * A 0 * C 0 + L 1 * A 1 * A 1 * C 1 + L 2 * A 2 * A 2 * C 2) := by
    have := hmod_to_dvd _ h201; simp only [Int.natCast_add, Int.natCast_mul] at this; exact this
  have e102 : (p : Int) ∣ (L 0 * A 0 * C 0 * C 0 + L 1 * A 1 * C 1 * C 1 + L 2 * A 2 * C 2 * C 2) := by
    have := hmod_to_dvd _ h102; simp only [Int.natCast_add, Int.natCast_mul] at this; exact this
  have e021 : (p : Int) ∣ (L 0 * B 0 * B 0 * C 0 + L 1 * B 1 * B 1 * C 1 + L 2 * B 2 * B 2 * C 2) := by
    have := hmod_to_dvd _ h021; simp only [Int.natCast_add, Int.natCast_mul] at this; exact this
  have e012 : (p : Int) ∣ (L 0 * B 0 * C 0 * C 0 + L 1 * B 1 * C 1 * C 1 + L 2 * B 2 * C 2 * C 2) := by
    have := hmod_to_dvd _ h012; simp only [Int.natCast_add, Int.natCast_mul] at this; exact this
  have h2term : ∀ (l1 a1 b1 c1 l2 a2 b2 c2 : Int),
      (p : Int) ∣ (l1 * a1 * b1 * c1 + l2 * a2 * b2 * c2 - 1) →
      (p : Int) ∣ (l1 * a1 * a1 * b1 + l2 * a2 * a2 * b2) →
      (p : Int) ∣ (l1 * a1 * b1 * b1 + l2 * a2 * b2 * b2) →
      (p : Int) ∣ (l1 * a1 * a1 * c1 + l2 * a2 * a2 * c2) →
      (p : Int) ∣ (l1 * a1 * c1 * c1 + l2 * a2 * c2 * c2) →
      False := by
    intro l1 a1 b1 c1 l2 a2 b2 c2 h1 h2 h3 h4 h5
    have hdetC : (p : Int) ∣ (l2 * a2 * c2 * (a2 * c1 - a1 * c2)) := by
      obtain ⟨k4, hk4⟩ := h4; obtain ⟨k5, hk5⟩ := h5; refine ⟨c1 * k4 - a1 * k5, ?_⟩; grind
    have hterm_nz : ∀ (u1 v1 w1 z1 u2 v2 w2 z2 : Int),
        (p : Int) ∣ (u1 * v1 * w1 * z1 + u2 * v2 * w2 * z2 - 1) →
        (p : Int) ∣ (u1 * v1 * v1 * w1 + u2 * v2 * v2 * w2) →
        (p : Int) ∣ (u1 * v1 * v1 * z1 + u2 * v2 * v2 * z2) →
        ¬ ((p : Int) ∣ (u2 * v2 * w2 * z2)) := by
      intro u1 v1 w1 z1 u2 v2 w2 z2 g1 g2 g3 hd2
      have hd1 : (p : Int) ∣ (u1 * v1 * w1 * z1 - 1) := by
        obtain ⟨k1, hk1⟩ := g1; obtain ⟨k2, hk2⟩ := hd2; exact ⟨k1 - k2, by grind⟩
      have hnz1 : ¬ ((p : Int) ∣ (u1 * v1 * w1 * z1)) := fun h => by
        obtain ⟨k1, hk1⟩ := hd1; obtain ⟨k2, hk2⟩ := h; exact hnot_dvd_one ⟨k2 - k1, by grind⟩
      have hnz_v1 : ¬ ((p : Int) ∣ v1) := fun h => hnz1 (by obtain ⟨k, hk⟩ := h; exact ⟨k * u1 * w1 * z1, by grind⟩)
      have hnz_u1v1w1 : ¬ ((p : Int) ∣ (u1 * v1 * w1)) := fun h => hnz1 (by obtain ⟨k, hk⟩ := h; exact ⟨k * z1, by grind⟩)
      have hnz_u1v1z1 : ¬ ((p : Int) ∣ (u1 * v1 * z1)) := fun h => hnz1 (by obtain ⟨k, hk⟩ := h; exact ⟨k * w1, by grind⟩)
      rcases hp_int_dvd_mul _ _ hd2 with h123 | hz2
      · rcases hp_int_dvd_mul _ _ h123 with h12 | hw2
        · have : (p : Int) ∣ v1 * (u1 * v1 * w1) := by
            obtain ⟨k2, hk2⟩ := g2; obtain ⟨k0, hk0⟩ := h12; exact ⟨k2 - k0 * v2 * w2, by grind⟩
          rcases hp_int_dvd_mul _ _ this with hv1 | hrest
          · exact hnz_v1 hv1
          · exact hnz_u1v1w1 hrest
        · have : (p : Int) ∣ v1 * (u1 * v1 * w1) := by
            obtain ⟨k2, hk2⟩ := g2; obtain ⟨k0, hk0⟩ := hw2; exact ⟨k2 - k0 * u2 * v2 * v2, by grind⟩
          rcases hp_int_dvd_mul _ _ this with hv1 | hrest
          · exact hnz_v1 hv1
          · exact hnz_u1v1w1 hrest
      · have : (p : Int) ∣ v1 * (u1 * v1 * z1) := by
          obtain ⟨k3, hk3⟩ := g3; obtain ⟨k0, hk0⟩ := hz2; exact ⟨k3 - k0 * u2 * v2 * v2, by grind⟩
        rcases hp_int_dvd_mul _ _ this with hv1 | hrest
        · exact hnz_v1 hv1
        · exact hnz_u1v1z1 hrest
    have hnz2 : ¬ ((p : Int) ∣ (l2 * a2 * b2 * c2)) := hterm_nz l1 a1 b1 c1 l2 a2 b2 c2 h1 h2 h4
    have hnz_l2a2c2 : ¬ ((p : Int) ∣ (l2 * a2 * c2)) := fun h => hnz2 (by obtain ⟨k, hk⟩ := h; exact ⟨k * b2, by grind⟩)
    have hpropC : (p : Int) ∣ (a2 * c1 - a1 * c2) := (hp_int_dvd_mul _ _ hdetC).resolve_left hnz_l2a2c2
    have hkill : (p : Int) ∣ (a1 * a2 * (l1 * a1 * b1 * c1 + l2 * a2 * b2 * c2)) := by
      obtain ⟨k2, hk2⟩ := h2; obtain ⟨kC, hkC⟩ := hpropC
      refine ⟨a2 * c1 * k2 - l2 * a2 * a2 * b2 * kC, ?_⟩; grind
    have ha1a2 : (p : Int) ∣ (a1 * a2) := by
      obtain ⟨k1, hk1⟩ := h1; obtain ⟨kk, hkk⟩ := hkill; exact ⟨kk - a1 * a2 * k1, by grind⟩
    have hnz1 : ¬ ((p : Int) ∣ (l1 * a1 * b1 * c1)) :=
      hterm_nz l2 a2 b2 c2 l1 a1 b1 c1
        (by obtain ⟨k, hk⟩ := h1; exact ⟨k, by grind⟩)
        (by obtain ⟨k, hk⟩ := h2; exact ⟨k, by grind⟩)
        (by obtain ⟨k, hk⟩ := h4; exact ⟨k, by grind⟩)
    rcases hp_int_dvd_mul _ _ ha1a2 with ha1 | ha2
    · exact hnz1 (by obtain ⟨k, hk⟩ := ha1; exact ⟨k * l1 * b1 * c1, by grind⟩)
    · exact hnz2 (by obtain ⟨k, hk⟩ := ha2; exact ⟨k * l2 * b2 * c2, by grind⟩)
  intro m hm
  have hkill_idx : ∀ (i j k : Fin 3),
      (p : Int) ∣ (L i * A i * B i * C i + L j * A j * B j * C j + L k * A k * B k * C k - 1) →
      (p : Int) ∣ (L i * A i * A i * B i + L j * A j * A j * B j + L k * A k * A k * B k) →
      (p : Int) ∣ (L i * A i * B i * B i + L j * A j * B j * B j + L k * A k * B k * B k) →
      (p : Int) ∣ (L i * A i * A i * C i + L j * A j * A j * C j + L k * A k * A k * C k) →
      (p : Int) ∣ (L i * A i * C i * C i + L j * A j * C j * C j + L k * A k * C k * C k) →
      (p : Int) ∣ (L i * B i * B i * C i + L j * B j * B j * C j + L k * B k * B k * C k) →
      (p : Int) ∣ (L i * B i * C i * C i + L j * B j * C j * C j + L k * B k * C k * C k) →
      (p : Int) ∣ (L k * A k * B k * C k) → False := by
    intro i j k g1 g2 g3 g4 g5 g6 g7 hdk
    rcases hp_int_dvd_mul _ _ hdk with hlab | hck
    · rcases hp_int_dvd_mul _ _ hlab with hla | hbk
      · exact h2term (L i) (A i) (B i) (C i) (L j) (A j) (B j) (C j)
          (by obtain ⟨q1, hq1⟩ := g1; obtain ⟨q0, hq0⟩ := hdk; exact ⟨q1 - q0, by grind⟩)
          (by obtain ⟨q2, hq2⟩ := g2; obtain ⟨q0, hq0⟩ := hla; exact ⟨q2 - q0 * A k * B k, by grind⟩)
          (by obtain ⟨q3, hq3⟩ := g3; obtain ⟨q0, hq0⟩ := hla; exact ⟨q3 - q0 * B k * B k, by grind⟩)
          (by obtain ⟨q4, hq4⟩ := g4; obtain ⟨q0, hq0⟩ := hla; exact ⟨q4 - q0 * A k * C k, by grind⟩)
          (by obtain ⟨q5, hq5⟩ := g5; obtain ⟨q0, hq0⟩ := hla; exact ⟨q5 - q0 * C k * C k, by grind⟩)
      · exact h2term (L i) (B i) (A i) (C i) (L j) (B j) (A j) (C j)
          (by obtain ⟨q1, hq1⟩ := g1; obtain ⟨q0, hq0⟩ := hdk; exact ⟨q1 - q0, by grind⟩)
          (by obtain ⟨q3, hq3⟩ := g3; obtain ⟨q0, hq0⟩ := hbk; exact ⟨q3 - q0 * L k * A k * B k, by grind⟩)
          (by obtain ⟨q2, hq2⟩ := g2; obtain ⟨q0, hq0⟩ := hbk; exact ⟨q2 - q0 * L k * A k * A k, by grind⟩)
          (by obtain ⟨q6, hq6⟩ := g6; obtain ⟨q0, hq0⟩ := hbk; exact ⟨q6 - q0 * L k * B k * C k, by grind⟩)
          (by obtain ⟨q7, hq7⟩ := g7; obtain ⟨q0, hq0⟩ := hbk; exact ⟨q7 - q0 * L k * C k * C k, by grind⟩)
    · exact h2term (L i) (C i) (A i) (B i) (L j) (C j) (A j) (B j)
        (by obtain ⟨q1, hq1⟩ := g1; obtain ⟨q0, hq0⟩ := hdk; exact ⟨q1 - q0, by grind⟩)
        (by obtain ⟨q5, hq5⟩ := g5; obtain ⟨q0, hq0⟩ := hck; exact ⟨q5 - q0 * L k * A k * C k, by grind⟩)
        (by obtain ⟨q4, hq4⟩ := g4; obtain ⟨q0, hq0⟩ := hck; exact ⟨q4 - q0 * L k * A k * A k, by grind⟩)
        (by obtain ⟨q7, hq7⟩ := g7; obtain ⟨q0, hq0⟩ := hck; exact ⟨q7 - q0 * L k * B k * C k, by grind⟩)
        (by obtain ⟨q6, hq6⟩ := g6; obtain ⟨q0, hq0⟩ := hck; exact ⟨q6 - q0 * L k * B k * B k, by grind⟩)
  match m with
  | ⟨0, _⟩ =>
    exact hkill_idx 1 2 0
      (by obtain ⟨q, hq⟩ := e111; exact ⟨q, by grind⟩)
      (by obtain ⟨q, hq⟩ := e210; exact ⟨q, by grind⟩)
      (by obtain ⟨q, hq⟩ := e120; exact ⟨q, by grind⟩)
      (by obtain ⟨q, hq⟩ := e201; exact ⟨q, by grind⟩)
      (by obtain ⟨q, hq⟩ := e102; exact ⟨q, by grind⟩)
      (by obtain ⟨q, hq⟩ := e021; exact ⟨q, by grind⟩)
      (by obtain ⟨q, hq⟩ := e012; exact ⟨q, by grind⟩) hm
  | ⟨1, _⟩ =>
    exact hkill_idx 0 2 1
      (by obtain ⟨q, hq⟩ := e111; exact ⟨q, by grind⟩)
      (by obtain ⟨q, hq⟩ := e210; exact ⟨q, by grind⟩)
      (by obtain ⟨q, hq⟩ := e120; exact ⟨q, by grind⟩)
      (by obtain ⟨q, hq⟩ := e201; exact ⟨q, by grind⟩)
      (by obtain ⟨q, hq⟩ := e102; exact ⟨q, by grind⟩)
      (by obtain ⟨q, hq⟩ := e021; exact ⟨q, by grind⟩)
      (by obtain ⟨q, hq⟩ := e012; exact ⟨q, by grind⟩) hm
  | ⟨2, _⟩ =>
    exact hkill_idx 0 1 2 e111 e210 e120 e201 e102 e021 e012 hm

/--
**Core 7-Equation Cubic Annihilator Obstruction over `𝔽_p`**:
If `p` is an odd prime with `p = 3` or `p % 3 = 2`, there do NOT exist weights `λ_1, λ_2, λ_3`
and 3 directions `(a_m, b_m, c_m)` in `𝔽_p^3` satisfying the 7 mixed cubic equations:
- `∑ λ_m a_m b_m c_m ≡ 1 (mod p)`,
- `∑ λ_m a_m² b_m ≡ ∑ λ_m a_m b_m² ≡ ∑ λ_m a_m² c_m ≡ ∑ λ_m a_m c_m² ≡ ∑ λ_m b_m² c_m ≡ ∑ λ_m b_m c_m² ≡ 0 (mod p)`.
-/
theorem seven_eq_obstruction_mod3 {p : Nat} (hp : IsPrime p) (hmod : p = 3 ∨ p % 3 = 2)
    (lam a b c : Fin 3 → Nat)
    (h111 : (lam 0 * a 0 * b 0 * c 0 + lam 1 * a 1 * b 1 * c 1 + lam 2 * a 2 * b 2 * c 2) % p = 1)
    (h210 : (lam 0 * a 0 * a 0 * b 0 + lam 1 * a 1 * a 1 * b 1 + lam 2 * a 2 * a 2 * b 2) % p = 0)
    (h120 : (lam 0 * a 0 * b 0 * b 0 + lam 1 * a 1 * b 1 * b 1 + lam 2 * a 2 * b 2 * b 2) % p = 0)
    (h201 : (lam 0 * a 0 * a 0 * c 0 + lam 1 * a 1 * a 1 * c 1 + lam 2 * a 2 * a 2 * c 2) % p = 0)
    (h102 : (lam 0 * a 0 * c 0 * c 0 + lam 1 * a 1 * c 1 * c 1 + lam 2 * a 2 * c 2 * c 2) % p = 0)
    (h021 : (lam 0 * b 0 * b 0 * c 0 + lam 1 * b 1 * b 1 * c 1 + lam 2 * b 2 * b 2 * c 2) % p = 0)
    (h012 : (lam 0 * b 0 * c 0 * c 0 + lam 1 * b 1 * c 1 * c 1 + lam 2 * b 2 * c 2 * c 2) % p = 0) :
    False := by
  -- Work cleanly in `Int` modulo `(p : Int)`!
  have hp_int_dvd_mul : ∀ x y : Int, (p : Int) ∣ x * y → (p : Int) ∣ x ∨ (p : Int) ∣ y := by
    intro x y ⟨k, hk⟩
    have hna : p ∣ x.natAbs * y.natAbs := by
      refine ⟨k.natAbs, ?_⟩
      have := congrArg Int.natAbs hk
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast] at this; exact this
    rcases hp.dvd_mul hna with ⟨q, hq⟩ | ⟨q, hq⟩
    · left
      by_cases hx : x ≥ 0
      · have h1 : ((x.natAbs : Nat) : Int) = x := by omega
        rw [hq, Int.natCast_mul] at h1; exact ⟨(q : Int), by omega⟩
      · have h1 : ((x.natAbs : Nat) : Int) = -x := by omega
        rw [hq, Int.natCast_mul] at h1; exact ⟨-(q : Int), by grind⟩
    · right
      by_cases hy : y ≥ 0
      · have h1 : ((y.natAbs : Nat) : Int) = y := by omega
        rw [hq, Int.natCast_mul] at h1; exact ⟨(q : Int), by omega⟩
      · have h1 : ((y.natAbs : Nat) : Int) = -y := by omega
        rw [hq, Int.natCast_mul] at h1; exact ⟨-(q : Int), by grind⟩
  have hmod_to_dvd : ∀ n : Nat, n % p = 0 → (p : Int) ∣ (n : Int) := by
    intro n h0
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h0
    exact ⟨(k : Int), by rw [hk, Int.natCast_mul]⟩
  have hnot_dvd_one : ¬ ((p : Int) ∣ (1 : Int)) := by
    rintro ⟨k, hk⟩; have hp2 := hp.1
    by_cases hk1 : k ≥ 1
    · have : (p : Int) * k ≥ (p : Int) * 1 := Int.mul_le_mul_of_nonneg_left hk1 (by omega); omega
    · by_cases hkm : k ≤ -1
      · have : (p : Int) * k ≤ (p : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hkm (by omega); omega
      · have hk0 : k = 0 := by omega
        rw [hk0] at hk; simp at hk
  let L : Fin 3 → Int := fun m => (lam m : Int)
  let A : Fin 3 → Int := fun m => (a m : Int)
  let B : Fin 3 → Int := fun m => (b m : Int)
  let C : Fin 3 → Int := fun m => (c m : Int)
  have e111 : (p : Int) ∣ (L 0 * A 0 * B 0 * C 0 + L 1 * A 1 * B 1 * C 1 + L 2 * A 2 * B 2 * C 2 - 1) := by
    have hdm := Nat.div_add_mod (lam 0 * a 0 * b 0 * c 0 + lam 1 * a 1 * b 1 * c 1 + lam 2 * a 2 * b 2 * c 2) p
    rw [h111] at hdm
    have hc : ((p * ((lam 0 * a 0 * b 0 * c 0 + lam 1 * a 1 * b 1 * c 1 + lam 2 * a 2 * b 2 * c 2) / p) + 1 : Nat) : Int) =
              ((lam 0 * a 0 * b 0 * c 0 + lam 1 * a 1 * b 1 * c 1 + lam 2 * a 2 * b 2 * c 2 : Nat) : Int) := congrArg Nat.cast hdm
    simp only [Int.natCast_add, Int.natCast_mul] at hc
    exact ⟨((lam 0 * a 0 * b 0 * c 0 + lam 1 * a 1 * b 1 * c 1 + lam 2 * a 2 * b 2 * c 2) / p : Nat), by dsimp only [L, A, B, C]; grind⟩
  have e210 : (p : Int) ∣ (L 0 * A 0 * A 0 * B 0 + L 1 * A 1 * A 1 * B 1 + L 2 * A 2 * A 2 * B 2) := by
    have := hmod_to_dvd _ h210; simp only [Int.natCast_add, Int.natCast_mul] at this; exact this
  have e120 : (p : Int) ∣ (L 0 * A 0 * B 0 * B 0 + L 1 * A 1 * B 1 * B 1 + L 2 * A 2 * B 2 * B 2) := by
    have := hmod_to_dvd _ h120; simp only [Int.natCast_add, Int.natCast_mul] at this; exact this
  have e201 : (p : Int) ∣ (L 0 * A 0 * A 0 * C 0 + L 1 * A 1 * A 1 * C 1 + L 2 * A 2 * A 2 * C 2) := by
    have := hmod_to_dvd _ h201; simp only [Int.natCast_add, Int.natCast_mul] at this; exact this
  have e102 : (p : Int) ∣ (L 0 * A 0 * C 0 * C 0 + L 1 * A 1 * C 1 * C 1 + L 2 * A 2 * C 2 * C 2) := by
    have := hmod_to_dvd _ h102; simp only [Int.natCast_add, Int.natCast_mul] at this; exact this
  have e021 : (p : Int) ∣ (L 0 * B 0 * B 0 * C 0 + L 1 * B 1 * B 1 * C 1 + L 2 * B 2 * B 2 * C 2) := by
    have := hmod_to_dvd _ h021; simp only [Int.natCast_add, Int.natCast_mul] at this; exact this
  have e012 : (p : Int) ∣ (L 0 * B 0 * C 0 * C 0 + L 1 * B 1 * C 1 * C 1 + L 2 * B 2 * C 2 * C 2) := by
    have := hmod_to_dvd _ h012; simp only [Int.natCast_add, Int.natCast_mul] at this; exact this
  -- Step 1: Helper killing the 2-term system! If `p ∣ L i * A i * B i * C i` for some `i`, then `False`!
  have h2term : ∀ (l1 a1 b1 c1 l2 a2 b2 c2 : Int),
      (p : Int) ∣ (l1 * a1 * b1 * c1 + l2 * a2 * b2 * c2 - 1) →
      (p : Int) ∣ (l1 * a1 * a1 * b1 + l2 * a2 * a2 * b2) →
      (p : Int) ∣ (l1 * a1 * b1 * b1 + l2 * a2 * b2 * b2) →
      (p : Int) ∣ (l1 * a1 * a1 * c1 + l2 * a2 * a2 * c2) →
      (p : Int) ∣ (l1 * a1 * c1 * c1 + l2 * a2 * c2 * c2) →
      False := by
    intro l1 a1 b1 c1 l2 a2 b2 c2 h1 h2 h3 h4 h5
    -- Eliminate term 1 between h2 and h3: `p ∣ l2 * a2 * b2 * (a2 * b1 - a1 * b2)`!
    have hdetB : (p : Int) ∣ (l2 * a2 * b2 * (a2 * b1 - a1 * b2)) := by
      obtain ⟨k2, hk2⟩ := h2; obtain ⟨k3, hk3⟩ := h3
      refine ⟨b1 * k2 - a1 * k3, ?_⟩; grind
    -- Eliminate term 1 between h4 and h5: `p ∣ l2 * a2 * c2 * (a2 * c1 - a1 * c2)`!
    have hdetC : (p : Int) ∣ (l2 * a2 * c2 * (a2 * c1 - a1 * c2)) := by
      obtain ⟨k4, hk4⟩ := h4; obtain ⟨k5, hk5⟩ := h5
      refine ⟨c1 * k4 - a1 * k5, ?_⟩; grind
    -- Also check if `p ∣ l2 * a2 * b2 * c2`: then `h1` forces `p ∣ l1 * a1 * b1 * c1 - 1`,
    -- while `h2` gives `p ∣ l1 * a1 * a1 * b1` ⇒ `p ∣ l1 * a1 * b1` ⇒ `p ∣ 1`, contradiction!
    have hterm_nz : ∀ (u1 v1 w1 z1 u2 v2 w2 z2 : Int),
        (p : Int) ∣ (u1 * v1 * w1 * z1 + u2 * v2 * w2 * z2 - 1) →
        (p : Int) ∣ (u1 * v1 * v1 * w1 + u2 * v2 * v2 * w2) →
        (p : Int) ∣ (u1 * v1 * v1 * z1 + u2 * v2 * v2 * z2) →
        ¬ ((p : Int) ∣ (u2 * v2 * w2 * z2)) := by
      intro u1 v1 w1 z1 u2 v2 w2 z2 g1 g2 g3 hd2
      have hd1 : (p : Int) ∣ (u1 * v1 * w1 * z1 - 1) := by
        obtain ⟨k1, hk1⟩ := g1; obtain ⟨k2, hk2⟩ := hd2; exact ⟨k1 - k2, by grind⟩
      have hnz1 : ¬ ((p : Int) ∣ (u1 * v1 * w1 * z1)) := fun h => by
        obtain ⟨k1, hk1⟩ := hd1; obtain ⟨k2, hk2⟩ := h; exact hnot_dvd_one ⟨k2 - k1, by grind⟩
      have hnz_v1 : ¬ ((p : Int) ∣ v1) := fun h => hnz1 (by obtain ⟨k, hk⟩ := h; exact ⟨k * u1 * w1 * z1, by grind⟩)
      have hnz_u1v1w1 : ¬ ((p : Int) ∣ (u1 * v1 * w1)) := fun h => hnz1 (by obtain ⟨k, hk⟩ := h; exact ⟨k * z1, by grind⟩)
      have hnz_u1v1z1 : ¬ ((p : Int) ∣ (u1 * v1 * z1)) := fun h => hnz1 (by obtain ⟨k, hk⟩ := h; exact ⟨k * w1, by grind⟩)
      rcases hp_int_dvd_mul _ _ hd2 with h123 | hz2
      · rcases hp_int_dvd_mul _ _ h123 with h12 | hw2
        · -- `p ∣ u2 * v2`, so `p ∣ u1 * v1 * v1 * w1` by g2!
          have : (p : Int) ∣ v1 * (u1 * v1 * w1) := by
            obtain ⟨k2, hk2⟩ := g2; obtain ⟨k0, hk0⟩ := h12; exact ⟨k2 - k0 * v2 * w2, by grind⟩
          rcases hp_int_dvd_mul _ _ this with hv1 | hrest
          · exact hnz_v1 hv1
          · exact hnz_u1v1w1 hrest
        · -- `p ∣ w2`, so `p ∣ u1 * v1 * v1 * w1` by g2!
          have : (p : Int) ∣ v1 * (u1 * v1 * w1) := by
            obtain ⟨k2, hk2⟩ := g2; obtain ⟨k0, hk0⟩ := hw2; exact ⟨k2 - k0 * u2 * v2 * v2, by grind⟩
          rcases hp_int_dvd_mul _ _ this with hv1 | hrest
          · exact hnz_v1 hv1
          · exact hnz_u1v1w1 hrest
      · -- `p ∣ z2`, so `p ∣ u1 * v1 * v1 * z1` by g3!
        have : (p : Int) ∣ v1 * (u1 * v1 * z1) := by
          obtain ⟨k3, hk3⟩ := g3; obtain ⟨k0, hk0⟩ := hz2; exact ⟨k3 - k0 * u2 * v2 * v2, by grind⟩
        rcases hp_int_dvd_mul _ _ this with hv1 | hrest
        · exact hnz_v1 hv1
        · exact hnz_u1v1z1 hrest
    have hnz2 : ¬ ((p : Int) ∣ (l2 * a2 * b2 * c2)) := hterm_nz l1 a1 b1 c1 l2 a2 b2 c2 h1 h2 h4
    have hnz_l2a2b2 : ¬ ((p : Int) ∣ (l2 * a2 * b2)) := fun h => hnz2 (by obtain ⟨k, hk⟩ := h; exact ⟨k * c2, by grind⟩)
    have hnz_l2a2c2 : ¬ ((p : Int) ∣ (l2 * a2 * c2)) := fun h => hnz2 (by obtain ⟨k, hk⟩ := h; exact ⟨k * b2, by grind⟩)
    have hpropB : (p : Int) ∣ (a2 * b1 - a1 * b2) := (hp_int_dvd_mul _ _ hdetB).resolve_left hnz_l2a2b2
    have hpropC : (p : Int) ∣ (a2 * c1 - a1 * c2) := (hp_int_dvd_mul _ _ hdetC).resolve_left hnz_l2a2c2
    -- Now multiply `h1` by `a1 * a2`: `a1 * a2 * (l1 a1 b1 c1 + l2 a2 b2 c2) ≡ a2 * c1 * (l1 a1^2 b1 + l2 a2^2 b2) ≡ 0 (mod p)`!!
    have hkill : (p : Int) ∣ (a1 * a2 * (l1 * a1 * b1 * c1 + l2 * a2 * b2 * c2)) := by
      obtain ⟨k2, hk2⟩ := h2; obtain ⟨kB, hkB⟩ := hpropB; obtain ⟨kC, hkC⟩ := hpropC
      -- Check identity: `a1 * a2 * (l1 a1 b1 c1 + l2 a2 b2 c2) - a2 * c1 * (l1 a1^2 b1 + l2 a2^2 b2) = l2 * a2^2 * (a1 * b2 * c2 - a2 * b2 * c1)`
      -- `= - l2 * a2^2 * b2 * (a2 * c1 - a1 * c2)`!!
      refine ⟨a2 * c1 * k2 - l2 * a2 * a2 * b2 * kC, ?_⟩; grind
    -- Hence `p ∣ a1 * a2 * 1 = a1 * a2`!
    have ha1a2 : (p : Int) ∣ (a1 * a2) := by
      obtain ⟨k1, hk1⟩ := h1; obtain ⟨kk, hkk⟩ := hkill
      exact ⟨kk - a1 * a2 * k1, by grind⟩
    have hnz1 : ¬ ((p : Int) ∣ (l1 * a1 * b1 * c1)) :=
      hterm_nz l2 a2 b2 c2 l1 a1 b1 c1
        (by obtain ⟨k, hk⟩ := h1; exact ⟨k, by grind⟩)
        (by obtain ⟨k, hk⟩ := h2; exact ⟨k, by grind⟩)
        (by obtain ⟨k, hk⟩ := h4; exact ⟨k, by grind⟩)
    rcases hp_int_dvd_mul _ _ ha1a2 with ha1 | ha2
    · exact hnz1 (by obtain ⟨k, hk⟩ := ha1; exact ⟨k * l1 * b1 * c1, by grind⟩)
    · exact hnz2 (by obtain ⟨k, hk⟩ := ha2; exact ⟨k * l2 * b2 * c2, by grind⟩)
  -- Therefore EVERY `L m, A m, B m, C m` (`m ∈ {0, 1, 2}`) is NOT divisible by `p`!
  have hall_nz : ∀ m : Fin 3, ¬ ((p : Int) ∣ (L m * A m * B m * C m)) := by
    intro m hm
    have hkill_idx : ∀ (i j k : Fin 3),
        (p : Int) ∣ (L i * A i * B i * C i + L j * A j * B j * C j + L k * A k * B k * C k - 1) →
        (p : Int) ∣ (L i * A i * A i * B i + L j * A j * A j * B j + L k * A k * A k * B k) →
        (p : Int) ∣ (L i * A i * B i * B i + L j * A j * B j * B j + L k * A k * B k * B k) →
        (p : Int) ∣ (L i * A i * A i * C i + L j * A j * A j * C j + L k * A k * A k * C k) →
        (p : Int) ∣ (L i * A i * C i * C i + L j * A j * C j * C j + L k * A k * C k * C k) →
        (p : Int) ∣ (L i * B i * B i * C i + L j * B j * B j * C j + L k * B k * B k * C k) →
        (p : Int) ∣ (L i * B i * C i * C i + L j * B j * C j * C j + L k * B k * C k * C k) →
        (p : Int) ∣ (L k * A k * B k * C k) → False := by
      intro i j k g1 g2 g3 g4 g5 g6 g7 hdk
      rcases hp_int_dvd_mul _ _ hdk with hlab | hck
      · rcases hp_int_dvd_mul _ _ hlab with hla | hbk
        · -- `p ∣ L k * A k`! Kill all 5 A-equations immediately!
          exact h2term (L i) (A i) (B i) (C i) (L j) (A j) (B j) (C j)
            (by obtain ⟨q1, hq1⟩ := g1; obtain ⟨q0, hq0⟩ := hdk; exact ⟨q1 - q0, by grind⟩)
            (by obtain ⟨q2, hq2⟩ := g2; obtain ⟨q0, hq0⟩ := hla; exact ⟨q2 - q0 * A k * B k, by grind⟩)
            (by obtain ⟨q3, hq3⟩ := g3; obtain ⟨q0, hq0⟩ := hla; exact ⟨q3 - q0 * B k * B k, by grind⟩)
            (by obtain ⟨q4, hq4⟩ := g4; obtain ⟨q0, hq0⟩ := hla; exact ⟨q4 - q0 * A k * C k, by grind⟩)
            (by obtain ⟨q5, hq5⟩ := g5; obtain ⟨q0, hq0⟩ := hla; exact ⟨q5 - q0 * C k * C k, by grind⟩)
        · -- `p ∣ B k`! Swap role of A and B in `h2term`!
          exact h2term (L i) (B i) (A i) (C i) (L j) (B j) (A j) (C j)
            (by obtain ⟨q1, hq1⟩ := g1; obtain ⟨q0, hq0⟩ := hdk; exact ⟨q1 - q0, by grind⟩)
            (by obtain ⟨q3, hq3⟩ := g3; obtain ⟨q0, hq0⟩ := hbk; exact ⟨q3 - q0 * L k * A k * B k, by grind⟩)
            (by obtain ⟨q2, hq2⟩ := g2; obtain ⟨q0, hq0⟩ := hbk; exact ⟨q2 - q0 * L k * A k * A k, by grind⟩)
            (by obtain ⟨q6, hq6⟩ := g6; obtain ⟨q0, hq0⟩ := hbk; exact ⟨q6 - q0 * L k * B k * C k, by grind⟩)
            (by obtain ⟨q7, hq7⟩ := g7; obtain ⟨q0, hq0⟩ := hbk; exact ⟨q7 - q0 * L k * C k * C k, by grind⟩)
      · -- `p ∣ C k`! Swap role of A and C in `h2term`!
        exact h2term (L i) (C i) (A i) (B i) (L j) (C j) (A j) (B j)
          (by obtain ⟨q1, hq1⟩ := g1; obtain ⟨q0, hq0⟩ := hdk; exact ⟨q1 - q0, by grind⟩)
          (by obtain ⟨q5, hq5⟩ := g5; obtain ⟨q0, hq0⟩ := hck; exact ⟨q5 - q0 * L k * A k * C k, by grind⟩)
          (by obtain ⟨q4, hq4⟩ := g4; obtain ⟨q0, hq0⟩ := hck; exact ⟨q4 - q0 * L k * A k * A k, by grind⟩)
          (by obtain ⟨q7, hq7⟩ := g7; obtain ⟨q0, hq0⟩ := hck; exact ⟨q7 - q0 * L k * B k * C k, by grind⟩)
          (by obtain ⟨q6, hq6⟩ := g6; obtain ⟨q0, hq0⟩ := hck; exact ⟨q6 - q0 * L k * B k * B k, by grind⟩)
    match m with
    | ⟨0, _⟩ =>
      exact hkill_idx 1 2 0
        (by obtain ⟨q, hq⟩ := e111; exact ⟨q, by grind⟩)
        (by obtain ⟨q, hq⟩ := e210; exact ⟨q, by grind⟩)
        (by obtain ⟨q, hq⟩ := e120; exact ⟨q, by grind⟩)
        (by obtain ⟨q, hq⟩ := e201; exact ⟨q, by grind⟩)
        (by obtain ⟨q, hq⟩ := e102; exact ⟨q, by grind⟩)
        (by obtain ⟨q, hq⟩ := e021; exact ⟨q, by grind⟩)
        (by obtain ⟨q, hq⟩ := e012; exact ⟨q, by grind⟩) hm
    | ⟨1, _⟩ =>
      exact hkill_idx 0 2 1
        (by obtain ⟨q, hq⟩ := e111; exact ⟨q, by grind⟩)
        (by obtain ⟨q, hq⟩ := e210; exact ⟨q, by grind⟩)
        (by obtain ⟨q, hq⟩ := e120; exact ⟨q, by grind⟩)
        (by obtain ⟨q, hq⟩ := e201; exact ⟨q, by grind⟩)
        (by obtain ⟨q, hq⟩ := e102; exact ⟨q, by grind⟩)
        (by obtain ⟨q, hq⟩ := e021; exact ⟨q, by grind⟩)
        (by obtain ⟨q, hq⟩ := e012; exact ⟨q, by grind⟩) hm
    | ⟨2, _⟩ =>
      exact hkill_idx 0 1 2 e111 e210 e120 e201 e102 e021 e012 hm
  -- Extract individual non-divisibility and normalize `u_m = b_m / a_m`, `v_m = c_m / a_m`, `μ_m = λ_m * a_m^3` mod `p`!
  have hA_nz : ∀ m : Fin 3, (a m) % p ≠ 0 := by
    intro m h0; exact hall_nz m (by obtain ⟨q, hq⟩ := hmod_to_dvd _ h0; exact ⟨q * L m * B m * C m, by dsimp only [A]; grind⟩)
  have hB_nz : ∀ m : Fin 3, (b m) % p ≠ 0 := by
    intro m h0; exact hall_nz m (by obtain ⟨q, hq⟩ := hmod_to_dvd _ h0; exact ⟨q * L m * A m * C m, by dsimp only [B]; grind⟩)
  have hC_nz : ∀ m : Fin 3, (c m) % p ≠ 0 := by
    intro m h0; exact hall_nz m (by obtain ⟨q, hq⟩ := hmod_to_dvd _ h0; exact ⟨q * L m * A m * B m, by dsimp only [C]; grind⟩)
  have hL_nz : ∀ m : Fin 3, (lam m) % p ≠ 0 := by
    intro m h0; exact hall_nz m (by obtain ⟨q, hq⟩ := hmod_to_dvd _ h0; exact ⟨q * A m * B m * C m, by dsimp only [L]; grind⟩)
  let invA : Fin 3 → Nat := fun m => modInv p ((a m) % p)
  have hinvA : ∀ m : Fin 3, ((a m : Int) * (invA m : Int) - 1) % (p : Int) = 0 := by
    intro m
    have hsp := modInv_spec hp (by have := hA_nz m; omega) (Nat.mod_lt (a m) hp.pos)
    have h1 : (a m * invA m) % p = 1 := by
      dsimp only [invA]; have h := hsp.2; rw [Nat.mul_mod] at h ⊢; rwa [Nat.mod_mod] at h
    have hdm := Nat.div_add_mod (a m * invA m) p; rw [h1] at hdm
    have hc : ((p * ((a m * invA m) / p) + 1 : Nat) : Int) = ((a m * invA m : Nat) : Int) := congrArg Nat.cast hdm
    simp only [Int.natCast_add, Int.natCast_mul] at hc
    have hsub : (a m : Int) * (invA m : Int) - 1 = (p : Int) * (((a m * invA m) / p : Nat) : Int) := by grind
    rw [hsub, Int.mul_emod_right]
  let U : Fin 3 → Int := fun m => (((b m * invA m) % p : Nat) : Int)
  let V : Fin 3 → Int := fun m => (((c m * invA m) % p : Nat) : Int)
  let M : Fin 3 → Int := fun m => (L m) * (A m) * (A m) * (A m)
  have hAU : ∀ m : Fin 3, (p : Int) ∣ (A m * U m - B m) := by
    intro m
    have hdm := Nat.div_add_mod (b m * invA m) p
    have hc : ((p * ((b m * invA m) / p) + (b m * invA m) % p : Nat) : Int) = ((b m * invA m : Nat) : Int) := congrArg Nat.cast hdm
    simp only [Int.natCast_add, Int.natCast_mul] at hc
    have hi := hinvA m
    have hdm2 := Int.mul_ediv_add_emod ((a m : Int) * (invA m : Int) - 1) (p : Int)
    rw [hi, Int.add_zero] at hdm2
    refine ⟨(B m) * (((a m : Int) * (invA m : Int) - 1) / (p : Int)) - (A m) * (((b m * invA m) / p : Nat) : Int), ?_⟩
    dsimp only [A, B, U]; grind
  have hAV : ∀ m : Fin 3, (p : Int) ∣ (A m * V m - C m) := by
    intro m
    have hdm := Nat.div_add_mod (c m * invA m) p
    have hc : ((p * ((c m * invA m) / p) + (c m * invA m) % p : Nat) : Int) = ((c m * invA m : Nat) : Int) := congrArg Nat.cast hdm
    simp only [Int.natCast_add, Int.natCast_mul] at hc
    have hi := hinvA m
    have hdm2 := Int.mul_ediv_add_emod ((a m : Int) * (invA m : Int) - 1) (p : Int)
    rw [hi, Int.add_zero] at hdm2
    refine ⟨(C m) * (((a m : Int) * (invA m : Int) - 1) / (p : Int)) - (A m) * (((c m * invA m) / p : Nat) : Int), ?_⟩
    dsimp only [A, C, V]; grind
  have hdvd_to_mod0 : ∀ n : Nat, (p : Int) ∣ (n : Int) → n % p = 0 := by
    intro n ⟨q, hq⟩
    have : (n : Int) % (p : Int) = 0 := by rw [hq, Int.mul_emod_right]
    omega
  have hM_nz : ∀ m : Fin 3, ¬ ((p : Int) ∣ M m) := by
    intro m hm; dsimp only [M] at hm
    rcases hp_int_dvd_mul _ _ hm with h1 | ha
    · rcases hp_int_dvd_mul _ _ h1 with h2 | ha
      · rcases hp_int_dvd_mul _ _ h2 with hl | ha
        · exact hL_nz m (hdvd_to_mod0 (lam m) hl)
        · exact hA_nz m (hdvd_to_mod0 (a m) ha)
      · exact hA_nz m (hdvd_to_mod0 (a m) ha)
    · exact hA_nz m (hdvd_to_mod0 (a m) ha)
  have hU_nz : ∀ m : Fin 3, ¬ ((p : Int) ∣ U m) := by
    intro m hu
    obtain ⟨k1, hk1⟩ := hAU m; obtain ⟨k2, hk2⟩ := hu
    exact hB_nz m (hdvd_to_mod0 (b m) ⟨A m * k2 - k1, by grind⟩)
  have hV_nz : ∀ m : Fin 3, ¬ ((p : Int) ∣ V m) := by
    intro m hv
    obtain ⟨k1, hk1⟩ := hAV m; obtain ⟨k2, hk2⟩ := hv
    exact hC_nz m (hdvd_to_mod0 (c m) ⟨A m * k2 - k1, by grind⟩)
  -- Convert the 7 equations into `(M, U, V)`!
  have hMU1 : (p : Int) ∣ (M 0 * U 0 + M 1 * U 1 + M 2 * U 2) := by
    obtain ⟨k, hk⟩ := e210; obtain ⟨u0, hu0⟩ := hAU 0; obtain ⟨u1, hu1⟩ := hAU 1; obtain ⟨u2, hu2⟩ := hAU 2
    refine ⟨k + L 0 * A 0 * A 0 * u0 + L 1 * A 1 * A 1 * u1 + L 2 * A 2 * A 2 * u2, ?_⟩; dsimp only [M]; grind
  have hMU2 : (p : Int) ∣ (M 0 * U 0 * U 0 + M 1 * U 1 * U 1 + M 2 * U 2 * U 2) := by
    obtain ⟨k, hk⟩ := e120; obtain ⟨u0, hu0⟩ := hAU 0; obtain ⟨u1, hu1⟩ := hAU 1; obtain ⟨u2, hu2⟩ := hAU 2
    refine ⟨k + L 0 * A 0 * (A 0 * U 0 + B 0) * u0 + L 1 * A 1 * (A 1 * U 1 + B 1) * u1 + L 2 * A 2 * (A 2 * U 2 + B 2) * u2, ?_⟩
    dsimp only [M]; grind
  have hMV1 : (p : Int) ∣ (M 0 * V 0 + M 1 * V 1 + M 2 * V 2) := by
    obtain ⟨k, hk⟩ := e201; obtain ⟨v0, hv0⟩ := hAV 0; obtain ⟨v1, hv1⟩ := hAV 1; obtain ⟨v2, hv2⟩ := hAV 2
    refine ⟨k + L 0 * A 0 * A 0 * v0 + L 1 * A 1 * A 1 * v1 + L 2 * A 2 * A 2 * v2, ?_⟩; dsimp only [M]; grind
  have hMV2 : (p : Int) ∣ (M 0 * V 0 * V 0 + M 1 * V 1 * V 1 + M 2 * V 2 * V 2) := by
    obtain ⟨k, hk⟩ := e102; obtain ⟨v0, hv0⟩ := hAV 0; obtain ⟨v1, hv1⟩ := hAV 1; obtain ⟨v2, hv2⟩ := hAV 2
    refine ⟨k + L 0 * A 0 * (A 0 * V 0 + C 0) * v0 + L 1 * A 1 * (A 1 * V 1 + C 1) * v1 + L 2 * A 2 * (A 2 * V 2 + C 2) * v2, ?_⟩
    dsimp only [M]; grind
  have hMUV : (p : Int) ∣ (M 0 * U 0 * V 0 + M 1 * U 1 * V 1 + M 2 * U 2 * V 2 - 1) := by
    obtain ⟨k, hk⟩ := e111
    obtain ⟨u0, hu0⟩ := hAU 0; obtain ⟨u1, hu1⟩ := hAU 1; obtain ⟨u2, hu2⟩ := hAU 2
    obtain ⟨v0, hv0⟩ := hAV 0; obtain ⟨v1, hv1⟩ := hAV 1; obtain ⟨v2, hv2⟩ := hAV 2
    refine ⟨k + L 0 * A 0 * (A 0 * U 0 * v0 + C 0 * u0) + L 1 * A 1 * (A 1 * U 1 * v1 + C 1 * u1) + L 2 * A 2 * (A 2 * U 2 * v2 + C 2 * u2), ?_⟩
    dsimp only [M]; grind
  have hMU2V : (p : Int) ∣ (M 0 * U 0 * U 0 * V 0 + M 1 * U 1 * U 1 * V 1 + M 2 * U 2 * U 2 * V 2) := by
    obtain ⟨k, hk⟩ := e021
    obtain ⟨u0, hu0⟩ := hAU 0; obtain ⟨u1, hu1⟩ := hAU 1; obtain ⟨u2, hu2⟩ := hAU 2
    obtain ⟨v0, hv0⟩ := hAV 0; obtain ⟨v1, hv1⟩ := hAV 1; obtain ⟨v2, hv2⟩ := hAV 2
    refine ⟨k + L 0 * (A 0 * A 0 * U 0 * U 0 * v0 + (A 0 * U 0 + B 0) * C 0 * u0) +
                L 1 * (A 1 * A 1 * U 1 * U 1 * v1 + (A 1 * U 1 + B 1) * C 1 * u1) +
                L 2 * (A 2 * A 2 * U 2 * U 2 * v2 + (A 2 * U 2 + B 2) * C 2 * u2), ?_⟩
    dsimp only [M]; grind
  have hMUV2 : (p : Int) ∣ (M 0 * U 0 * V 0 * V 0 + M 1 * U 1 * V 1 * V 1 + M 2 * U 2 * V 2 * V 2) := by
    obtain ⟨k, hk⟩ := e012
    obtain ⟨u0, hu0⟩ := hAU 0; obtain ⟨u1, hu1⟩ := hAU 1; obtain ⟨u2, hu2⟩ := hAU 2
    obtain ⟨v0, hv0⟩ := hAV 0; obtain ⟨v1, hv1⟩ := hAV 1; obtain ⟨v2, hv2⟩ := hAV 2
    refine ⟨k + L 0 * (A 0 * U 0 * (A 0 * V 0 + C 0) * v0 + C 0 * C 0 * u0) +
                L 1 * (A 1 * U 1 * (A 1 * V 1 + C 1) * v1 + C 1 * C 1 * u1) +
                L 2 * (A 2 * U 2 * (A 2 * V 2 + C 2) * v2 + C 2 * C 2 * u2), ?_⟩
    dsimp only [M]; grind
  -- Step 2: `U 0, U 1, U 2` MUST be pairwise distinct mod `p` (and similarly `V 0, V 1, V 2`)!
  have hpair_dist : ∀ (X Y : Fin 3 → Int),
      (∀ m, ¬ ((p : Int) ∣ X m)) →
      (p : Int) ∣ (M 0 * X 0 + M 1 * X 1 + M 2 * X 2) →
      (p : Int) ∣ (M 0 * X 0 * X 0 + M 1 * X 1 * X 1 + M 2 * X 2 * X 2) →
      (p : Int) ∣ (M 0 * Y 0 + M 1 * Y 1 + M 2 * Y 2) →
      (p : Int) ∣ (M 0 * X 0 * Y 0 + M 1 * X 1 * Y 1 + M 2 * X 2 * Y 2 - 1) →
      ¬ ((p : Int) ∣ (X 0 - X 1)) ∧ ¬ ((p : Int) ∣ (X 0 - X 2)) ∧ ¬ ((p : Int) ∣ (X 1 - X 2)) := by
    intro X Y hXnz hX1 hX2 hY1 hXY
    have hkill_eq : ∀ (i j k : Fin 3),
        (p : Int) ∣ (M i * X i + M j * X j + M k * X k) →
        (p : Int) ∣ (M i * X i * X i + M j * X j * X j + M k * X k * X k) →
        (p : Int) ∣ (M i * Y i + M j * Y j + M k * Y k) →
        (p : Int) ∣ (M i * X i * Y i + M j * X j * Y j + M k * X k * Y k - 1) →
        ¬ ((p : Int) ∣ (X i - X j)) := by
      intro i j k gX1 gX2 gY1 gXY hij
      -- `X i ≡ X j` ⇒ `M k * X k * (X k - X i) ≡ 0` ⇒ `X k ≡ X i` ⇒ `∑ M_m X_m Y_m ≡ X_i ∑ M_m Y_m ≡ 0 ≢ 1`!
      have hXk : (p : Int) ∣ (M k * X k * (X k - X i)) := by
        obtain ⟨q1, hq1⟩ := gX1; obtain ⟨q2, hq2⟩ := gX2; obtain ⟨qij, hqij⟩ := hij
        refine ⟨q2 - X i * q1 + M j * X j * qij, ?_⟩; grind
      have hki : (p : Int) ∣ (X k - X i) :=
        (hp_int_dvd_mul _ _ hXk).resolve_left (fun h => by rcases hp_int_dvd_mul _ _ h with hm | hx; exact hM_nz k hm; exact hXnz k hx)
      have h1_dvd : (p : Int) ∣ (1 : Int) := by
        obtain ⟨qY, hqY⟩ := gY1; obtain ⟨qXY, hqXY⟩ := gXY; obtain ⟨qij, hqij⟩ := hij; obtain ⟨qki, hqki⟩ := hki
        exact ⟨X i * qY - qXY - M j * Y j * qij + M k * Y k * qki, by grind⟩
      exact hnot_dvd_one h1_dvd
    refine ⟨hkill_eq 0 1 2 hX1 hX2 hY1 hXY,
            hkill_eq 0 2 1 (by obtain ⟨q, hq⟩ := hX1; exact ⟨q, by grind⟩) (by obtain ⟨q, hq⟩ := hX2; exact ⟨q, by grind⟩)
                           (by obtain ⟨q, hq⟩ := hY1; exact ⟨q, by grind⟩) (by obtain ⟨q, hq⟩ := hXY; exact ⟨q, by grind⟩),
            hkill_eq 1 2 0 (by obtain ⟨q, hq⟩ := hX1; exact ⟨q, by grind⟩) (by obtain ⟨q, hq⟩ := hX2; exact ⟨q, by grind⟩)
                           (by obtain ⟨q, hq⟩ := hY1; exact ⟨q, by grind⟩) (by obtain ⟨q, hq⟩ := hXY; exact ⟨q, by grind⟩)⟩
  obtain ⟨hU01, hU02, hU12⟩ := hpair_dist U V hU_nz hMU1 hMU2 hMV1 hMUV
  obtain ⟨hV01, hV02, hV12⟩ := hpair_dist V U hV_nz hMV1 hMV2 hMU1 (by obtain ⟨q, hq⟩ := hMUV; exact ⟨q, by grind⟩)
  -- Instant kill for `p = 3`! `U 0, U 1, U 2 ∈ {1, 2}` cannot be 3 pairwise distinct elements!
  rcases hmod with rfl | hp2
  · have h0 : U 0 = 1 ∨ U 0 = 2 := by
      dsimp only [U]; have hlt := Nat.mod_lt (b 0 * invA 0) (by omega : 3 > 0)
      have hnz := hU_nz 0; dsimp only [U] at hnz
      have : (b 0 * invA 0) % 3 ≠ 0 := fun h => hnz ⟨0, by rw [h]; simp⟩
      omega
    have h1 : U 1 = 1 ∨ U 1 = 2 := by
      dsimp only [U]; have hlt := Nat.mod_lt (b 1 * invA 1) (by omega : 3 > 0)
      have hnz := hU_nz 1; dsimp only [U] at hnz
      have : (b 1 * invA 1) % 3 ≠ 0 := fun h => hnz ⟨0, by rw [h]; simp⟩
      omega
    have h2 : U 2 = 1 ∨ U 2 = 2 := by
      dsimp only [U]; have hlt := Nat.mod_lt (b 2 * invA 2) (by omega : 3 > 0)
      have hnz := hU_nz 2; dsimp only [U] at hnz
      have : (b 2 * invA 2) % 3 ≠ 0 := fun h => hnz ⟨0, by rw [h]; simp⟩
      omega
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact hU01 ⟨0, by omega⟩
    · exact hU01 ⟨0, by omega⟩
    · exact hU02 ⟨0, by omega⟩
    · exact hU12 ⟨0, by omega⟩
    · exact hU12 ⟨0, by omega⟩
    · exact hU02 ⟨0, by omega⟩
    · exact hU01 ⟨0, by omega⟩
    · exact hU01 ⟨0, by omega⟩
  -- Step 3 (General `p ≡ 2 (mod 3)`): Both `(M_m U_m)` and `(M_m V_m^2)` lie in the 1D nullspace of
  -- `{∑ x_m = 0, ∑ x_m U_m = 0}`, forcing `V_m^2 * U_0 ≡ V_0^2 * U_m (mod p)` for all `m`!
  -- By symmetry, `U_m^2 * V_0 ≡ U_0^2 * V_m (mod p)` for all `m`!
  -- Combining gives `U_1^3 ≡ U_0^3 (mod p)` with `U_1 ≢ U_0 (mod p)`!
  have hcollinear : ∀ (X Y : Fin 3 → Int),
      ¬ ((p : Int) ∣ (X 1 - X 2)) →
      (p : Int) ∣ (M 0 * X 0 + M 1 * X 1 + M 2 * X 2) →
      (p : Int) ∣ (M 0 * X 0 * X 0 + M 1 * X 1 * X 1 + M 2 * X 2 * X 2) →
      (p : Int) ∣ (M 0 * Y 0 * Y 0 + M 1 * Y 1 * Y 1 + M 2 * Y 2 * Y 2) →
      (p : Int) ∣ (M 0 * X 0 * Y 0 * Y 0 + M 1 * X 1 * Y 1 * Y 1 + M 2 * X 2 * Y 2 * Y 2) →
      (p : Int) ∣ (Y 1 * Y 1 * X 0 - Y 0 * Y 0 * X 1) := by
    intro X Y hX12 g1 g2 g3 g4
    -- Set `r_m := M_m * (Y_m^2 * X_0 - Y_0^2 * X_m)`! Notice `r_0 = 0`, `r_1 + r_2 ≡ 0`, `X_1 r_1 + X_2 r_2 ≡ 0`!
    -- Therefore `(X_1 - X_2) * r_1 ≡ 0 (mod p)`! Since `p ∤ (X_1 - X_2)` and `p ∤ M_1`, `p ∣ (Y_1^2 X_0 - Y_0^2 X_1)`!
    have hr1 : (p : Int) ∣ ((X 1 - X 2) * (M 1 * (Y 1 * Y 1 * X 0 - Y 0 * Y 0 * X 1))) := by
      obtain ⟨k1, hk1⟩ := g1; obtain ⟨k2, hk2⟩ := g2; obtain ⟨k3, hk3⟩ := g3; obtain ⟨k4, hk4⟩ := g4
      exact ⟨X 0 * (k4 - X 2 * k3) - Y 0 * Y 0 * (k2 - X 2 * k1),
        collinear_alg_aux (p : Int) (M 0) (M 1) (M 2) (X 0) (X 1) (X 2) (Y 0) (Y 1) (Y 2) k1 k2 k3 k4 hk1 hk2 hk3 hk4⟩
    have hmr1 := (hp_int_dvd_mul _ _ hr1).resolve_left hX12
    exact (hp_int_dvd_mul _ _ hmr1).resolve_left (hM_nz 1)
  have hUV_sq := hcollinear U V hU12 hMU1 hMU2 hMV2 hMUV2
  have hVU_sq := hcollinear V U hV12 hMV1 hMV2 hMU2 (by obtain ⟨q, hq⟩ := hMU2V; exact ⟨q, by grind⟩)
  -- Combine `V_1^2 U_0 ≡ V_0^2 U_1` and `U_1^2 V_0 ≡ U_0^2 V_1`:
  -- Multiply `(U_1^2 V_0)^2 ≡ (U_0^2 V_1)^2` by `U_0`: `U_1^4 V_0^2 U_0 ≡ U_0^4 (V_1^2 U_0) ≡ U_0^4 (V_0^2 U_1)`!
  -- Cancel `V_0^2 * U_0 * U_1`: `p ∣ (U_1^3 - U_0^3)`!
  have hcube_eq : (p : Int) ∣ (U 1 * U 1 * U 1 - U 0 * U 0 * U 0) := by
    have hbig : (p : Int) ∣ ((V 0 * V 0 * U 0 * U 1) * (U 1 * U 1 * U 1 - U 0 * U 0 * U 0)) := by
      obtain ⟨k1, hk1⟩ := hUV_sq; obtain ⟨k2, hk2⟩ := hVU_sq
      exact ⟨U 0 * (U 1 * U 1 * V 0 + U 0 * U 0 * V 1) * k2 + U 0 * U 0 * U 0 * U 0 * k1,
        cube_combine_alg_aux (p : Int) (U 0) (U 1) (V 0) (V 1) k1 k2 hk1 hk2⟩
    have hnz_pre : ¬ ((p : Int) ∣ (V 0 * V 0 * U 0 * U 1)) := by
      intro h
      rcases hp_int_dvd_mul _ _ h with h1 | hu1
      · rcases hp_int_dvd_mul _ _ h1 with h2 | hu0
        · rcases hp_int_dvd_mul _ _ h2 with hv0 | hv0 <;> exact hV_nz 0 hv0
        · exact hU_nz 0 hu0
      · exact hU_nz 1 hu1
    exact (hp_int_dvd_mul _ _ hbig).resolve_left hnz_pre
  -- Set `t := (U_1 * inv(U_0)) % p`: `t ≠ 1`, `t > 0`, `t^3 % p = 1`!
  let u0n : Nat := (b 0 * invA 0) % p
  let u1n : Nat := (b 1 * invA 1) % p
  have hu0_pos : u0n > 0 := by
    have hnz := hU_nz 0; dsimp only [U] at hnz
    by_cases h0 : u0n = 0
    · exfalso; exact hnz ⟨0, by dsimp only [u0n] at h0; rw [h0]; simp⟩
    · omega
  have hu0_lt : u0n < p := Nat.mod_lt _ hp.pos
  let invU0 := modInv p u0n
  have hinvU0 := modInv_spec hp hu0_pos hu0_lt
  let t : Nat := (u1n * invU0) % p
  have ht_lt : t < p := Nat.mod_lt _ hp.pos
  have ht3 : (t * t * t) % p = 1 := by
    have hcube_nat : (u1n * u1n * u1n) % p = (u0n * u0n * u0n) % p := by
      obtain ⟨q, hq⟩ := hcube_eq
      change (u1n : Int) * (u1n : Int) * (u1n : Int) - (u0n : Int) * (u0n : Int) * (u0n : Int) = (p : Int) * q at hq
      have h1 := Int.mul_ediv_add_emod ((u1n * u1n * u1n : Nat) : Int) (p : Int)
      have h2 := Int.mul_ediv_add_emod ((u0n * u0n * u0n : Nat) : Int) (p : Int)
      have hm1 : ((u1n * u1n * u1n : Nat) : Int) % (p : Int) = ((u1n * u1n * u1n) % p : Int) :=
        (Int.natCast_emod (u1n * u1n * u1n) p).symm
      have hm2 : ((u0n * u0n * u0n : Nat) : Int) % (p : Int) = ((u0n * u0n * u0n) % p : Int) :=
        (Int.natCast_emod (u0n * u0n * u0n) p).symm
      rw [hm1] at h1; rw [hm2] at h2
      simp only [Int.natCast_mul] at h1 h2
      have hdiff : ((u1n * u1n * u1n) % p : Int) - ((u0n * u0n * u0n) % p : Int) =
          (p : Int) * (q - ((u1n : Int) * (u1n : Int) * (u1n : Int)) / (p : Int) + ((u0n : Int) * (u0n : Int) * (u0n : Int)) / (p : Int)) :=
        cube_mod_diff_alg_aux (p : Int) _ _ q _ _ _ _ hq h1 h2
      generalize q - ((u1n : Int) * (u1n : Int) * (u1n : Int)) / (p : Int) + ((u0n : Int) * (u0n : Int) * (u0n : Int)) / (p : Int) = w at hdiff
      have hl1 := Nat.mod_lt (u1n * u1n * u1n) hp.pos
      have hl2 := Nat.mod_lt (u0n * u0n * u0n) hp.pos
      have hw0 : w = 0 := by
        by_cases hwp : w ≥ 1
        · have : (p : Int) * w ≥ (p : Int) * 1 := Int.mul_le_mul_of_nonneg_left hwp (by omega); omega
        · by_cases hwn : w ≤ -1
          · have : (p : Int) * w ≤ (p : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hwn (by omega); omega
          · omega
      rw [hw0] at hdiff; omega
    have h1 : (t * t * t) % p = ((u1n * u1n * u1n) % p * ((invU0 * invU0 * invU0) % p)) % p := by
      dsimp only [t]; rw [mul3_mod_aux, ← Nat.mul_mod, mul3_pair_reorder_aux]
    rw [h1, hcube_nat]
    have h2_gen : ∀ A B : Nat, ((A * A * A) % p * ((B * B * B) % p)) % p =
                  ((A * B) % p * ((A * B) % p) * ((A * B) % p)) % p := fun A B => by
      rw [mul3_mod_aux, ← Nat.mul_mod, mul3_pair_reorder_aux]
    rw [h2_gen u0n invU0, hinvU0.2, Nat.one_mul, Nat.mod_eq_of_lt (by have := hp.1; omega)]
  -- By Fermat's Little Theorem (`p - 1 = 3*q + 1`): `1 = t^{p-1} = (t^3)^q * t ≡ t (mod p)` ⇒ `t = 1`!
  have ht_nz : t % p ≠ 0 := by
    rw [Nat.mod_eq_of_lt ht_lt]; intro ht0; rw [ht0] at ht3; simp at ht3
  have hflt := fermat_little_unit hp ht_nz
  let q := (p - 1) / 3
  have hq_eq : p - 1 = 3 * q + 1 := by dsimp only [q]; omega
  rw [hq_eq, Nat.pow_succ, Nat.pow_mul] at hflt
  have ht3_pow : (t ^ 3) % p = 1 := by
    have : t ^ 3 = t * t * t := by simp [Nat.pow_succ]
    rw [this]; exact ht3
  have h1q : ((t ^ 3) ^ q) % p = 1 := by
    clear hflt; induction q with
    | zero => simp only [Nat.pow_zero]; exact Nat.mod_eq_of_lt (by have := hp.1; omega)
    | succ r ihr =>
      rw [Nat.pow_succ, Nat.mul_mod, ihr, ht3_pow, Nat.one_mul, Nat.mod_eq_of_lt (by have := hp.1; omega)]
  rw [Nat.mul_mod, h1q, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt ht_lt] at hflt
  -- `t = 1` ⇒ `u1n ≡ u0n (mod p)` ⇒ `p ∣ (U 0 - U 1)`, contradicting `hU01`!
  have hu_eq : u1n = u0n := by
    have hmul := congrArg (fun z => (z * u0n) % p) (show (u1n * invU0) % p = 1 from hflt)
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc, Nat.mul_comm invU0 u0n,
        Nat.mul_mod u1n, hinvU0.2, Nat.mul_one, Nat.mod_mod, Nat.one_mul,
        Nat.mod_eq_of_lt (Nat.mod_lt _ hp.pos), Nat.mod_eq_of_lt hu0_lt] at hmul
    exact hmul
  exact hU01 ⟨0, by change (u0n : Int) - (u1n : Int) = (p : Int) * 0; rw [hu_eq]; simp⟩

/-- Trilinearity of 3rd discrete difference for any single-qudit phase `f ∈ 𝒞_d^{(3), 1}`:
`Δ_{s1} Δ_{s2} Δ_{s3} f(0) ≡ (s1 * s2 * s3) · Δ_1^3 f(0) (mod 1)`, AND `p · Δ_1^3 f(0) ≡ 0 (mod 1)`! -/
theorem single_site_level3_trilinear {p : Nat} (hp : IsPrime p) (f : Vec p 1 → QPhase)
    (hf : InDiagClifford p 1 hp.pos 3 f) :
    let e1 : Vec p 1 := fun _ => ⟨1, by have := hp.1; omega⟩
    let κ : QPhase := delta hp.pos e1 (delta hp.pos e1 (delta hp.pos e1 f)) (vecZero p 1 hp.pos)
    (QPhase.EqMod1 (QPhase.nsmul p κ) 0) ∧
    (∀ (s1 s2 s3 : Vec p 1) (x : Vec p 1),
      QPhase.EqMod1 (delta hp.pos s1 (delta hp.pos s2 (delta hp.pos s3 f)) x)
        (QPhase.nsmul ((s1 ⟨0, by omega⟩).val * (s2 ⟨0, by omega⟩).val * (s3 ⟨0, by omega⟩).val) κ)) := by
  intro e1 κ
  -- Step 1: For ANY level-1 function `g : Vec p 1 → QPhase`, `Δ_s g(x) ≡ s · Δ_1 g(0) (mod 1)`!
  have hlin1 : ∀ (g : Vec p 1 → QPhase), InDiagClifford p 1 hp.pos 1 g →
      ∀ (s x : Vec p 1), QPhase.EqMod1 (delta hp.pos s g x) (QPhase.nsmul (s ⟨0, by omega⟩).val (delta hp.pos e1 g (vecZero p 1 hp.pos))) := by
    intro g hg s x
    have hconst : ∀ v y z, QPhase.EqMod1 (delta hp.pos v g y) (delta hp.pos v g z) := fun v y z => hg v y z
    have hstep : ∀ t : Nat,
        QPhase.EqMod1 (delta hp.pos (vecScale hp.pos t e1) g (vecZero p 1 hp.pos))
          (QPhase.nsmul t (delta hp.pos e1 g (vecZero p 1 hp.pos))) := by
      intro t; induction t with
      | zero =>
        rw [vecScale_zero]; unfold delta; rw [vecAdd_zero]
        exact QPhase.eqMod1_trans (QPhase.eqMod1_sub_self _) (QPhase.eqMod1_symm (QPhase.eqMod1_zero_zsmul _))
      | succ m ihm =>
        rw [vecScale_succ]
        refine QPhase.eqMod1_trans (delta_vecAdd hp.pos (vecScale hp.pos m e1) e1 g (vecZero p 1 hp.pos)) ?_
        -- `Δ_{m e1} (Δ_{e1} g) 0 ≡ 0` since `Δ_{e1} g` is constant!
        have hd0 : QPhase.EqMod1 (delta hp.pos (vecScale hp.pos m e1) (delta hp.pos e1 g) (vecZero p 1 hp.pos)) 0 := by
          unfold delta; rw [QPhase.eqMod1_sub_zero_iff]; exact hg e1 _ _
        refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (QPhase.eqMod1_add_congr ihm (QPhase.eqMod1_refl _)) hd0) ?_
        refine QPhase.eqMod1_trans (QPhase.eqMod1_add_zero _) ?_
        have h1 : QPhase.EqMod1 (delta hp.pos e1 g (vecZero p 1 hp.pos)) (QPhase.nsmul 1 (delta hp.pos e1 g (vecZero p 1 hp.pos))) :=
          QPhase.eqMod1_symm (QPhase.eqMod1_one_zsmul _)
        refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (QPhase.eqMod1_refl _) h1) ?_
        simp only [QPhase.nsmul, Int.natCast_add]; exact QPhase.eqMod1_symm (QPhase.eqMod1_add_zsmul _ _ _)
    have hs_eq : s = vecScale hp.pos (s ⟨0, by omega⟩).val e1 := by
      funext i; apply Fin.ext
      have hi : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega)
      rw [hi]; simp only [vecScale, e1, Nat.mul_one, Nat.mod_eq_of_lt (s ⟨0, by omega⟩).isLt]
    refine QPhase.eqMod1_trans (hconst s x (vecZero p 1 hp.pos)) ?_
    have hst := hstep (s ⟨0, by omega⟩).val
    rwa [← hs_eq] at hst
  -- Helper: `delta u (delta v h) = delta v (delta u h)` mod 1!
  have hdelta_comm : ∀ (u v : Vec p 1) (h : Vec p 1 → QPhase) (x : Vec p 1),
      QPhase.EqMod1 (delta hp.pos u (delta hp.pos v h) x) (delta hp.pos v (delta hp.pos u h) x) := by
    intro u v h x; unfold delta
    rw [vecAdd_assoc, vecAdd_comm hp.pos u v, ← vecAdd_assoc]
    generalize h (vecAdd hp.pos (vecAdd hp.pos x v) u) = A
    generalize h (vecAdd hp.pos x u) = B
    generalize h (vecAdd hp.pos x v) = C
    generalize h x = D
    apply QPhase.eqMod1_of_eqQ; unfold QPhase.EqQ
    change ((A.num * (B.den : Int) + (-B.num) * (A.den : Int)) * ((C.den * D.den : Nat) : Int) +
            (-(C.num * (D.den : Int) + (-D.num) * (C.den : Int))) * ((A.den * B.den : Nat) : Int)) *
           (((A.den * C.den) * (B.den * D.den) : Nat) : Int) =
           ((A.num * (C.den : Int) + (-C.num) * (A.den : Int)) * ((B.den * D.den : Nat) : Int) +
            (-(B.num * (D.den : Int) + (-D.num) * (B.den : Int))) * ((A.den * C.den : Nat) : Int)) *
           (((A.den * B.den) * (C.den * D.den) : Nat) : Int)
    simp only [Int.natCast_mul]; grind
  -- Part 1: `p · κ ≡ 0` by taking `t = p` in `hlin1`'s step!
  have hpκ : QPhase.EqMod1 (QPhase.nsmul p κ) 0 := by
    let g := delta hp.pos e1 (delta hp.pos e1 f)
    have hg : InDiagClifford p 1 hp.pos 1 g := (hf e1) e1
    have hstep : ∀ t : Nat,
        QPhase.EqMod1 (delta hp.pos (vecScale hp.pos t e1) g (vecZero p 1 hp.pos)) (QPhase.nsmul t κ) := by
      intro t; induction t with
      | zero =>
        rw [vecScale_zero]; unfold delta; rw [vecAdd_zero]
        exact QPhase.eqMod1_trans (QPhase.eqMod1_sub_self _) (QPhase.eqMod1_symm (QPhase.eqMod1_zero_zsmul _))
      | succ m ihm =>
        rw [vecScale_succ]
        refine QPhase.eqMod1_trans (delta_vecAdd hp.pos (vecScale hp.pos m e1) e1 g (vecZero p 1 hp.pos)) ?_
        have hd0 : QPhase.EqMod1 (delta hp.pos (vecScale hp.pos m e1) (delta hp.pos e1 g) (vecZero p 1 hp.pos)) 0 := by
          unfold delta; rw [QPhase.eqMod1_sub_zero_iff]; exact hg e1 _ _
        refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (QPhase.eqMod1_add_congr ihm (QPhase.eqMod1_refl _)) hd0) ?_
        refine QPhase.eqMod1_trans (QPhase.eqMod1_add_zero _) ?_
        have h1 : QPhase.EqMod1 κ (QPhase.nsmul 1 κ) := QPhase.eqMod1_symm (QPhase.eqMod1_one_zsmul _)
        refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (QPhase.eqMod1_refl _) h1) ?_
        simp only [QPhase.nsmul, Int.natCast_add]; exact QPhase.eqMod1_symm (QPhase.eqMod1_add_zsmul _ _ _)
    have hp0 := hstep p
    rw [vecScale_p] at hp0
    unfold delta at hp0; rw [vecAdd_zero] at hp0
    exact QPhase.eqMod1_trans (QPhase.eqMod1_symm hp0) (QPhase.eqMod1_sub_self _)
  -- Part 2: Apply `hlin1` three times, commuting `delta` between each step!
  refine ⟨hpκ, fun s1 s2 s3 x => ?_⟩
  have h1 := hlin1 (delta hp.pos s2 (delta hp.pos s3 f)) ((hf s3) s2) s1 x
  have h2 : QPhase.EqMod1 (delta hp.pos e1 (delta hp.pos s2 (delta hp.pos s3 f)) (vecZero p 1 hp.pos))
      (QPhase.nsmul (s2 ⟨0, by omega⟩).val (delta hp.pos e1 (delta hp.pos e1 (delta hp.pos s3 f)) (vecZero p 1 hp.pos))) := by
    refine QPhase.eqMod1_trans (hdelta_comm e1 s2 (delta hp.pos s3 f) (vecZero p 1 hp.pos)) ?_
    exact hlin1 (delta hp.pos e1 (delta hp.pos s3 f)) ((hf s3) e1) s2 (vecZero p 1 hp.pos)
  have h3 : QPhase.EqMod1 (delta hp.pos e1 (delta hp.pos e1 (delta hp.pos s3 f)) (vecZero p 1 hp.pos))
      (QPhase.nsmul (s3 ⟨0, by omega⟩).val κ) := by
    have hc1 := delta_congr hp.pos e1 (fun z => hdelta_comm e1 s3 f z) (vecZero p 1 hp.pos)
    have hc2 := hdelta_comm e1 s3 (delta hp.pos e1 f) (vecZero p 1 hp.pos)
    refine QPhase.eqMod1_trans (QPhase.eqMod1_trans hc1 hc2) ?_
    exact hlin1 (delta hp.pos e1 (delta hp.pos e1 f)) ((hf e1) e1) s3 (vecZero p 1 hp.pos)
  refine QPhase.eqMod1_trans h1 ?_
  refine QPhase.eqMod1_trans (QPhase.eqMod1_zsmul_congr _ (QPhase.eqMod1_trans h2 (QPhase.eqMod1_zsmul_congr _ h3))) ?_
  apply QPhase.eqMod1_of_eqQ; unfold QPhase.nsmul QPhase.zsmul QPhase.EqQ
  simp only [Int.natCast_mul]; grind

/--
Extract the 7 mixed cubic equations over `𝔽_p` from ANY 3-ancilla level-3 decomposition of `CCZ_p`
(for **every** prime `p`, with NO `p % 3` assumption).
-/
private theorem ccz_3anc_extract_seven_eqs {p : Nat} (hp : IsPrime p)
    (c0 : QPhase) (N : Fin 3 → Vec p 3) (f_std f_anc : Fin 3 → Vec p 1 → QPhase)
    (hf_std : ∀ i : Fin 3, InDiagClifford p 1 hp.pos 3 (f_std i))
    (hf_anc : ∀ b : Fin 3, InDiagClifford p 1 hp.pos 3 (f_anc b))
    (hdecomp : ∀ x : Vec p 3,
      QPhase.EqMod1 (cczPhase hp.pos x)
        (c0 + QPhase.sumList (List.finRange 3) (fun i => f_std i (fun _ => x i)) +
              QPhase.sumList (List.finRange 3) (fun b => f_anc b (fun _ => vecDot hp.pos (N b) x)))) :
    ∃ lam : Fin 3 → Nat,
      let a : Fin 3 → Nat := fun m => (N m 0).val
      let b : Fin 3 → Nat := fun m => (N m 1).val
      let c : Fin 3 → Nat := fun m => (N m 2).val
      ((lam 0 * a 0 * b 0 * c 0 + lam 1 * a 1 * b 1 * c 1 + lam 2 * a 2 * b 2 * c 2) % p = 1) ∧
      ((lam 0 * a 0 * a 0 * b 0 + lam 1 * a 1 * a 1 * b 1 + lam 2 * a 2 * a 2 * b 2) % p = 0) ∧
      ((lam 0 * a 0 * b 0 * b 0 + lam 1 * a 1 * b 1 * b 1 + lam 2 * a 2 * b 2 * b 2) % p = 0) ∧
      ((lam 0 * a 0 * a 0 * c 0 + lam 1 * a 1 * a 1 * c 1 + lam 2 * a 2 * a 2 * c 2) % p = 0) ∧
      ((lam 0 * a 0 * c 0 * c 0 + lam 1 * a 1 * c 1 * c 1 + lam 2 * a 2 * c 2 * c 2) % p = 0) ∧
      ((lam 0 * b 0 * b 0 * c 0 + lam 1 * b 1 * b 1 * c 1 + lam 2 * b 2 * b 2 * c 2) % p = 0) ∧
      ((lam 0 * b 0 * c 0 * c 0 + lam 1 * b 1 * c 1 * c 1 + lam 2 * b 2 * c 2 * c 2) % p = 0) := by
  have hp2 : p ≥ 2 := hp.1
  -- Extract exact residue `lam b ∈ {0, ..., p - 1}` for each ancilla's cubic derivative `κ_b ≡ lam b / p (mod 1)`!
  let e1 : Vec p 1 := fun _ => ⟨1, by omega⟩
  have hκ_res : ∀ b : Fin 3, ∃ r : Nat, r < p ∧
      QPhase.EqMod1 (delta hp.pos e1 (delta hp.pos e1 (delta hp.pos e1 (f_anc b))) (vecZero p 1 hp.pos))
                    (QPhase.mkFrac (r : Int) p hp.pos) := by
    intro b
    have hpκ := (single_site_level3_trilinear hp (f_anc b) (hf_anc b)).1
    let κ := delta hp.pos e1 (delta hp.pos e1 (delta hp.pos e1 (f_anc b))) (vecZero p 1 hp.pos)
    rw [QPhase.eqMod1_zero_iff] at hpκ
    obtain ⟨z, hz⟩ := hpκ
    change ((p : Int) * κ.num) = z * (κ.den : Int) at hz
    let r : Nat := (z % (p : Int)).toNat
    have hr_lt : r < p := by
      have h1 : 0 ≤ z % (p : Int) := Int.emod_nonneg z (by omega)
      have h2 : z % (p : Int) < (p : Int) := Int.emod_lt_of_pos z (by omega)
      dsimp only [r]; omega
    refine ⟨r, hr_lt, ?_⟩
    have hdm := Int.mul_ediv_add_emod z (p : Int)
    have hr_int : (r : Int) = z % (p : Int) := by
      have h1 : 0 ≤ z % (p : Int) := Int.emod_nonneg z (by omega)
      dsimp only [r]; omega
    refine ⟨z / (p : Int), ?_⟩
    change κ.num * (p : Int) - (r : Int) * (κ.den : Int) = (z / (p : Int)) * ((κ.den : Int) * (p : Int))
    grind
  obtain ⟨lam0, _, hlam0⟩ := hκ_res 0
  obtain ⟨lam1, _, hlam1⟩ := hκ_res 1
  obtain ⟨lam2, _, hlam2⟩ := hκ_res 2
  let lam : Fin 3 → Nat := fun m => if m.val = 0 then lam0 else if m.val = 1 then lam1 else lam2
  have hlam : ∀ b : Fin 3,
      QPhase.EqMod1 (delta hp.pos e1 (delta hp.pos e1 (delta hp.pos e1 (f_anc b))) (vecZero p 1 hp.pos))
                    (QPhase.mkFrac (lam b : Int) p hp.pos) := by
    intro b; match b with
    | ⟨0, _⟩ => exact hlam0
    | ⟨1, _⟩ => exact hlam1
    | ⟨2, _⟩ => exact hlam2
  -- Helper: compute `Δ_{e_i} Δ_{e_j} Δ_{e_k}` of the RHS at `0` when NOT all `i = j = k`!
  -- * `c0` gives `0`
  -- * `f_std m (x m)` gives `0` (because at least one of `i, j, k` differs from `m`, so `Δ_{e_r} (f_std m ∘ proj_m) = 0`!)
  -- * `f_anc b (N b · x)` gives `(N b i * N b j * N b k * lam b) / p (mod 1)`!
  have hdelta3_pull : ∀ (f : Vec p 1 → QPhase) (w : Vec p 3) (i j k : Fin 3) (x : Vec p 3),
      QPhase.EqMod1
        (delta hp.pos (vecBasis hp.pos i) (delta hp.pos (vecBasis hp.pos j) (delta hp.pos (vecBasis hp.pos k)
          (fun y => f (fun _ => vecDot hp.pos w y)))) x)
        (delta hp.pos (fun _ => w i) (delta hp.pos (fun _ => w j) (delta hp.pos (fun _ => w k) f)) (fun _ => vecDot hp.pos w x)) := by
    intro f w i j k
    have hstep : ∀ (g : Vec p 1 → QPhase) (r : Fin 3) (y : Vec p 3),
        delta hp.pos (vecBasis hp.pos r) (fun z => g (fun _ => vecDot hp.pos w z)) y =
        delta hp.pos (fun _ => w r) g (fun _ => vecDot hp.pos w y) := by
      intro g r y; unfold delta
      have hdot : vecDot hp.pos w (vecAdd hp.pos y (vecBasis hp.pos r)) =
                  ⟨((vecDot hp.pos w y).val + (w r).val) % p, Nat.mod_lt _ hp.pos⟩ := by
        apply Fin.ext; rw [vecDot_add_right]; congr 1
        rw [vecDot_comm hp.pos w (vecBasis hp.pos r)]; simp only [vecDot]
        have hb : ∀ m, sumNat m (fun t => if h : t < 3 then (vecBasis hp.pos r ⟨t, h⟩).val * (w ⟨t, h⟩).val else 0) =
            if r.val < m then (w r).val else 0 := by
          intro m; induction m with
          | zero => simp [sumNat]
          | succ s ihs =>
            simp only [sumNat, ihs]
            by_cases hs : s < 3
            · simp only [hs, ↓reduceDIte]
              by_cases hsr : s = r.val
              · have hfin : (⟨s, hs⟩ : Fin 3) = r := Fin.ext hsr
                simp only [hfin, vecBasis, ↓reduceIte, Nat.mod_eq_of_lt (show 1 < p by omega), Nat.one_mul,
                           show ¬(r.val < s) by omega, show r.val < s + 1 by omega, Nat.zero_add]
              · have hne : (⟨s, hs⟩ : Fin 3) ≠ r := fun h => hsr (congrArg Fin.val h)
                simp only [vecBasis, hne, ↓reduceIte, Nat.zero_mul, Nat.add_zero, show (r.val < s + 1) ↔ (r.val < s) by omega]
            · simp only [hs, ↓reduceDIte, show r.val < s by omega, show r.val < s + 1 by omega, ↓reduceIte, Nat.add_zero]
        rw [hb 3]; simp only [r.isLt, ↓reduceIte, Nat.mod_eq_of_lt (w r).isLt]
      have harg : vecAdd hp.pos (fun _ : Fin 1 => vecDot hp.pos w y) (fun _ : Fin 1 => w r) =
                  (fun _ : Fin 1 => vecDot hp.pos w (vecAdd hp.pos y (vecBasis hp.pos r))) := by
        funext _; rw [hdot]; rfl
      rw [harg]
    intro x
    have h1 : ∀ y, delta hp.pos (vecBasis hp.pos k) (fun z => f (fun _ => vecDot hp.pos w z)) y =
                   delta hp.pos (fun _ => w k) f (fun _ => vecDot hp.pos w y) := hstep f k
    have h2 : ∀ y, delta hp.pos (vecBasis hp.pos j) (delta hp.pos (vecBasis hp.pos k) (fun z => f (fun _ => vecDot hp.pos w z))) y =
                   delta hp.pos (fun _ => w j) (delta hp.pos (fun _ => w k) f) (fun _ => vecDot hp.pos w y) := by
      intro y; rw [show delta hp.pos (vecBasis hp.pos k) (fun z => f (fun _ => vecDot hp.pos w z)) =
                        (fun z => delta hp.pos (fun _ => w k) f (fun _ => vecDot hp.pos w z)) from funext h1]
      exact hstep _ j y
    rw [show delta hp.pos (vecBasis hp.pos j) (delta hp.pos (vecBasis hp.pos k) (fun z => f (fun _ => vecDot hp.pos w z))) =
             (fun z => delta hp.pos (fun _ => w j) (delta hp.pos (fun _ => w k) f) (fun _ => vecDot hp.pos w z)) from funext h2]
    rw [hstep _ i x]; exact QPhase.eqMod1_refl _
  -- Helper: `delta3` distributes over addition!
  have hdelta_add : ∀ (v : Vec p 3) (g1 g2 : Vec p 3 → QPhase) (x : Vec p 3),
      QPhase.EqMod1 (delta hp.pos v (fun y => g1 y + g2 y) x) (delta hp.pos v g1 x + delta hp.pos v g2 x) := by
    intro v g1 g2 x; unfold delta; dsimp only
    generalize g1 (vecAdd hp.pos x v) = A; generalize g2 (vecAdd hp.pos x v) = C
    generalize g1 x = B; generalize g2 x = D
    apply QPhase.eqMod1_of_eqQ; unfold QPhase.EqQ
    change (((A.num * (C.den : Int) + C.num * (A.den : Int)) * ((B.den * D.den : Nat) : Int) +
             (-(B.num * (D.den : Int) + D.num * (B.den : Int))) * ((A.den * C.den : Nat) : Int)) *
            (((A.den * B.den) * (C.den * D.den) : Nat) : Int)) =
           (((A.num * (B.den : Int) + (-B.num) * (A.den : Int)) * ((C.den * D.den : Nat) : Int) +
             (C.num * (D.den : Int) + (-D.num) * (C.den : Int)) * ((A.den * B.den : Nat) : Int)) *
            (((A.den * C.den) * (B.den * D.den) : Nat) : Int))
    simp only [Int.natCast_mul]; grind
  have hdelta3_add : ∀ (i j k : Fin 3) (g1 g2 : Vec p 3 → QPhase) (x : Vec p 3),
      QPhase.EqMod1
        (delta hp.pos (vecBasis hp.pos i) (delta hp.pos (vecBasis hp.pos j) (delta hp.pos (vecBasis hp.pos k) (fun y => g1 y + g2 y))) x)
        (delta hp.pos (vecBasis hp.pos i) (delta hp.pos (vecBasis hp.pos j) (delta hp.pos (vecBasis hp.pos k) g1)) x +
         delta hp.pos (vecBasis hp.pos i) (delta hp.pos (vecBasis hp.pos j) (delta hp.pos (vecBasis hp.pos k) g2)) x) := by
    intro i j k g1 g2 x
    have h1 := fun y => hdelta_add (vecBasis hp.pos k) g1 g2 y
    have h2 := fun y => QPhase.eqMod1_trans (delta_congr hp.pos (vecBasis hp.pos j) h1 y) (hdelta_add (vecBasis hp.pos j) _ _ y)
    exact QPhase.eqMod1_trans (delta_congr hp.pos (vecBasis hp.pos i) h2 x) (hdelta_add (vecBasis hp.pos i) _ _ x)
  -- Helper: any single-coordinate function `x ↦ f_std m (x m)` is killed by `Δ_{e_i} Δ_{e_j} Δ_{e_k}` whenever `¬(i = j ∧ j = k)`!
  have hdelta3_std_zero : ∀ (m i j k : Fin 3), ¬(i = j ∧ j = k) →
      QPhase.EqMod1
        (delta hp.pos (vecBasis hp.pos i) (delta hp.pos (vecBasis hp.pos j) (delta hp.pos (vecBasis hp.pos k)
          (fun y => f_std m (fun _ => y m)))) (vecZero p 3 hp.pos)) 0 := by
    intro m i j k hnot
    -- Rewrite `y m` as `vecDot (vecBasis m) y`!
    have hdot_m : ∀ y : Vec p 3, y m = vecDot hp.pos (vecBasis hp.pos m) y := by
      intro y; apply Fin.ext; simp only [vecDot]
      have hb : ∀ t, sumNat t (fun r => if h : r < 3 then (vecBasis hp.pos m ⟨r, h⟩).val * (y ⟨r, h⟩).val else 0) =
          if m.val < t then (y m).val else 0 := by
        intro t; induction t with
        | zero => simp [sumNat]
        | succ s ihs =>
          simp only [sumNat, ihs]
          by_cases hs : s < 3
          · simp only [hs, ↓reduceDIte]
            by_cases hsm : s = m.val
            · have hfin : (⟨s, hs⟩ : Fin 3) = m := Fin.ext hsm
              simp only [hfin, vecBasis, ↓reduceIte, Nat.mod_eq_of_lt (show 1 < p by omega), Nat.one_mul,
                         show ¬(m.val < s) by omega, show m.val < s + 1 by omega, Nat.zero_add]
            · have hne : (⟨s, hs⟩ : Fin 3) ≠ m := fun h => hsm (congrArg Fin.val h)
              simp only [vecBasis, hne, ↓reduceIte, Nat.zero_mul, Nat.add_zero, show (m.val < s + 1) ↔ (m.val < s) by omega]
          · simp only [hs, ↓reduceDIte, show m.val < s by omega, show m.val < s + 1 by omega, ↓reduceIte, Nat.add_zero]
      rw [hb 3]; simp only [m.isLt, ↓reduceIte, Nat.mod_eq_of_lt (y m).isLt]
    have hrew : (fun y : Vec p 3 => f_std m (fun _ => y m)) = (fun y : Vec p 3 => f_std m (fun _ => vecDot hp.pos (vecBasis hp.pos m) y)) := by
      funext y; rw [hdot_m y]
    rw [hrew]
    refine QPhase.eqMod1_trans (hdelta3_pull (f_std m) (vecBasis hp.pos m) i j k (vecZero p 3 hp.pos)) ?_
    refine QPhase.eqMod1_trans ((single_site_level3_trilinear hp (f_std m) (hf_std m)).2 _ _ _ _) ?_
    -- One of `i, j, k` differs from `m`, so `(vecBasis m i) * (vecBasis m j) * (vecBasis m k) = 0`!
    have h0prod : (vecBasis hp.pos m i).val * (vecBasis hp.pos m j).val * (vecBasis hp.pos m k).val = 0 := by
      by_cases hi : i = m
      · by_cases hj : j = m
        · have hk : k ≠ m := fun h => hnot ⟨by rw [hi, hj], by rw [hj, h]⟩
          simp [vecBasis, hk]
        · simp [vecBasis, hj]
      · simp [vecBasis, hi]
    rw [h0prod]; exact QPhase.eqMod1_zero_zsmul _
  -- Master identity for ANY mixed triple `(i, j, k)` (not all equal):
  -- `Δ_{e_i} Δ_{e_j} Δ_{e_k} cczPhase(0) ≡ (∑_{b=0}^2 lam b * N b i * N b j * N b k) / p (mod 1)`!
  have hmixed_eq : ∀ i j k : Fin 3, ¬(i = j ∧ j = k) →
      QPhase.EqMod1
        (delta hp.pos (vecBasis hp.pos i) (delta hp.pos (vecBasis hp.pos j) (delta hp.pos (vecBasis hp.pos k) (cczPhase hp.pos))) (vecZero p 3 hp.pos))
        (QPhase.mkFrac
          (((lam 0 * (N 0 i).val * (N 0 j).val * (N 0 k).val +
             lam 1 * (N 1 i).val * (N 1 j).val * (N 1 k).val +
             lam 2 * (N 2 i).val * (N 2 j).val * (N 2 k).val : Nat) : Int)) p hp.pos) := by
    intro i j k hnot
    have hcongr3 := delta_congr hp.pos (vecBasis hp.pos i)
      (delta_congr hp.pos (vecBasis hp.pos j) (delta_congr hp.pos (vecBasis hp.pos k) hdecomp)) (vecZero p 3 hp.pos)
    refine QPhase.eqMod1_trans hcongr3 ?_
    refine QPhase.eqMod1_trans (hdelta3_add i j k _ _ _) ?_
    refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (hdelta3_add i j k _ _ _) (QPhase.eqMod1_refl _)) ?_
    -- `c0` gives `0`!
    have hc0_0 : QPhase.EqMod1 (delta hp.pos (vecBasis hp.pos i) (delta hp.pos (vecBasis hp.pos j) (delta hp.pos (vecBasis hp.pos k) (fun _ => c0))) (vecZero p 3 hp.pos)) 0 := by
      have h1 : ∀ y, QPhase.EqMod1 (delta hp.pos (vecBasis hp.pos k) (fun _ => c0) y) 0 := fun _ => QPhase.eqMod1_sub_self c0
      have h2 : ∀ y, QPhase.EqMod1 (delta hp.pos (vecBasis hp.pos j) (delta hp.pos (vecBasis hp.pos k) (fun _ => c0)) y) 0 :=
        fun y => QPhase.eqMod1_trans (QPhase.eqMod1_sub_congr (h1 _) (h1 _)) (QPhase.eqMod1_sub_self 0)
      exact QPhase.eqMod1_trans (QPhase.eqMod1_sub_congr (h2 _) (h2 _)) (QPhase.eqMod1_sub_self 0)
    -- `sumList finRange 3 f_std` gives `0`!
    have hfin3 := finRange_three
    have hstd_0 : QPhase.EqMod1 (delta hp.pos (vecBasis hp.pos i) (delta hp.pos (vecBasis hp.pos j) (delta hp.pos (vecBasis hp.pos k)
        (fun y => QPhase.sumList (List.finRange 3) (fun m => f_std m (fun _ => y m))))) (vecZero p 3 hp.pos)) 0 := by
      rw [hfin3]; simp only [QPhase.sumList]
      refine QPhase.eqMod1_trans (hdelta3_add i j k _ _ _) ?_
      refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (hdelta3_std_zero 0 i j k hnot) (hdelta3_add i j k _ _ _)) ?_
      refine QPhase.eqMod1_trans (QPhase.eqMod1_zero_add _) ?_
      refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (hdelta3_std_zero 1 i j k hnot) (hdelta3_add i j k _ _ _)) ?_
      refine QPhase.eqMod1_trans (QPhase.eqMod1_zero_add _) ?_
      have hz0 : QPhase.EqMod1 (delta hp.pos (vecBasis hp.pos i) (delta hp.pos (vecBasis hp.pos j) (delta hp.pos (vecBasis hp.pos k) (fun _ => (0 : QPhase)))) (vecZero p 3 hp.pos)) 0 := by
        have h1 : ∀ y, QPhase.EqMod1 (delta hp.pos (vecBasis hp.pos k) (fun _ => (0 : QPhase)) y) 0 := fun _ => QPhase.eqMod1_sub_self 0
        have h2 : ∀ y, QPhase.EqMod1 (delta hp.pos (vecBasis hp.pos j) (delta hp.pos (vecBasis hp.pos k) (fun _ => (0 : QPhase))) y) 0 :=
          fun y => QPhase.eqMod1_trans (QPhase.eqMod1_sub_congr (h1 _) (h1 _)) (QPhase.eqMod1_sub_self 0)
        exact QPhase.eqMod1_trans (QPhase.eqMod1_sub_congr (h2 _) (h2 _)) (QPhase.eqMod1_sub_self 0)
      exact QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (hdelta3_std_zero 2 i j k hnot) hz0) (QPhase.eqMod1_add_zero 0)
    -- `sumList finRange 3 f_anc` gives `∑_{b=0}^2 (lam b * N b i * N b j * N b k) / p`!
    have hanc_term : ∀ b : Fin 3,
        QPhase.EqMod1
          (delta hp.pos (vecBasis hp.pos i) (delta hp.pos (vecBasis hp.pos j) (delta hp.pos (vecBasis hp.pos k)
            (fun y => f_anc b (fun _ => vecDot hp.pos (N b) y)))) (vecZero p 3 hp.pos))
          (QPhase.mkFrac ((lam b * (N b i).val * (N b j).val * (N b k).val : Nat) : Int) p hp.pos) := by
      intro b
      refine QPhase.eqMod1_trans (hdelta3_pull (f_anc b) (N b) i j k (vecZero p 3 hp.pos)) ?_
      refine QPhase.eqMod1_trans ((single_site_level3_trilinear hp (f_anc b) (hf_anc b)).2 _ _ _ _) ?_
      refine QPhase.eqMod1_trans (QPhase.eqMod1_zsmul_congr _ (hlam b)) ?_
      apply QPhase.eqMod1_of_eqQ; unfold QPhase.zsmul QPhase.mkFrac QPhase.EqQ
      dsimp only; simp only [Int.natCast_mul]; grind
    have hanc_sum : QPhase.EqMod1
        (delta hp.pos (vecBasis hp.pos i) (delta hp.pos (vecBasis hp.pos j) (delta hp.pos (vecBasis hp.pos k)
          (fun y => QPhase.sumList (List.finRange 3) (fun b => f_anc b (fun _ => vecDot hp.pos (N b) y))))) (vecZero p 3 hp.pos))
        (QPhase.mkFrac
          (((lam 0 * (N 0 i).val * (N 0 j).val * (N 0 k).val +
             lam 1 * (N 1 i).val * (N 1 j).val * (N 1 k).val +
             lam 2 * (N 2 i).val * (N 2 j).val * (N 2 k).val : Nat) : Int)) p hp.pos) := by
      rw [hfin3]; simp only [QPhase.sumList]
      refine QPhase.eqMod1_trans (hdelta3_add i j k _ _ _) ?_
      refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (hanc_term 0) (hdelta3_add i j k _ _ _)) ?_
      refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (QPhase.eqMod1_refl _) (QPhase.eqMod1_add_congr (hanc_term 1) (hdelta3_add i j k _ _ _))) ?_
      have hz0 : QPhase.EqMod1 (delta hp.pos (vecBasis hp.pos i) (delta hp.pos (vecBasis hp.pos j) (delta hp.pos (vecBasis hp.pos k) (fun _ => (0 : QPhase)))) (vecZero p 3 hp.pos)) 0 := by
        have h1 : ∀ y, QPhase.EqMod1 (delta hp.pos (vecBasis hp.pos k) (fun _ => (0 : QPhase)) y) 0 := fun _ => QPhase.eqMod1_sub_self 0
        have h2 : ∀ y, QPhase.EqMod1 (delta hp.pos (vecBasis hp.pos j) (delta hp.pos (vecBasis hp.pos k) (fun _ => (0 : QPhase))) y) 0 :=
          fun y => QPhase.eqMod1_trans (QPhase.eqMod1_sub_congr (h1 _) (h1 _)) (QPhase.eqMod1_sub_self 0)
        exact QPhase.eqMod1_trans (QPhase.eqMod1_sub_congr (h2 _) (h2 _)) (QPhase.eqMod1_sub_self 0)
      refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (QPhase.eqMod1_refl _) (QPhase.eqMod1_add_congr (QPhase.eqMod1_refl _) (QPhase.eqMod1_add_congr (hanc_term 2) hz0))) ?_
      apply QPhase.eqMod1_of_eqQ; unfold QPhase.EqQ
      generalize lam 0 * (N 0 i).val * (N 0 j).val * (N 0 k).val = T0
      generalize lam 1 * (N 1 i).val * (N 1 j).val * (N 1 k).val = T1
      generalize lam 2 * (N 2 i).val * (N 2 j).val * (N 2 k).val = T2
      change (((T0 : Int) * ((p * (p * 1) : Nat) : Int) +
               ((T1 : Int) * ((p * 1 : Nat) : Int) + ((T2 : Int) * 1 + 0 * (p : Int)) * (p : Int)) * (p : Int)) * (p : Int)) =
             (((T0 + T1 + T2 : Nat) : Int) * ((p * (p * (p * 1)) : Nat) : Int))
      simp only [Int.natCast_add, Int.natCast_mul]; grind
    refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (QPhase.eqMod1_trans (QPhase.eqMod1_add_congr hc0_0 hstd_0) (QPhase.eqMod1_add_zero 0)) hanc_sum) ?_
    exact QPhase.eqMod1_zero_add _
  -- Helper: evaluate `Δ_{e_i} Δ_{e_j} Δ_{e_k} cczPhase(0)` explicitly!
  -- Notice `cczPhase` is multilinear in `x_0, x_1, x_2` mod `1`:
  -- `Δ_{e_0} cczPhase(x) ≡ x_1 * x_2 / p`, `Δ_{e_1} (x_1 * x_2 / p) ≡ x_2 / p`, `Δ_{e_2} (x_2 / p) ≡ 1 / p`!
  -- And any repeated index `i = j` kills `cczPhase` (since `Δ_{e_0} cczPhase` is independent of `x_0`!)!
  have hccz_111 : QPhase.EqMod1
      (delta hp.pos (vecBasis hp.pos 0) (delta hp.pos (vecBasis hp.pos 1) (delta hp.pos (vecBasis hp.pos 2) (cczPhase hp.pos))) (vecZero p 3 hp.pos))
      (QPhase.mkFrac 1 p hp.pos) := by
    have h1lt : 1 < p := by omega
    have hd2 : ∀ y : Vec p 3, (y 2).val = 0 →
        QPhase.EqMod1 (delta hp.pos (vecBasis hp.pos 2) (cczPhase hp.pos) y)
          (QPhase.mkFrac (((y 0).val * (y 1).val : Nat) : Int) p hp.pos) := by
      intro y hy2; unfold delta cczPhase
      have h0 : (vecAdd hp.pos y (vecBasis hp.pos 2) 0).val = (y 0).val := by
        simp [vecAdd, vecBasis, Nat.mod_eq_of_lt (y 0).isLt]
      have h1 : (vecAdd hp.pos y (vecBasis hp.pos 2) 1).val = (y 1).val := by
        simp [vecAdd, vecBasis, Nat.mod_eq_of_lt (y 1).isLt]
      have h2 : (vecAdd hp.pos y (vecBasis hp.pos 2) 2).val = 1 := by
        simp [vecAdd, vecBasis, hy2, Nat.mod_eq_of_lt h1lt]
      change QPhase.EqMod1
        (QPhase.mkFrac (((vecAdd hp.pos y (vecBasis hp.pos 2) 0).val * (vecAdd hp.pos y (vecBasis hp.pos 2) 1).val * (vecAdd hp.pos y (vecBasis hp.pos 2) 2).val : Nat) : Int) p hp.pos -
         QPhase.mkFrac (((y 0).val * (y 1).val * (y 2).val : Nat) : Int) p hp.pos) _
      rw [h0, h1, h2, hy2, Nat.mul_one, Nat.mul_zero]
      apply QPhase.eqMod1_of_eqQ; unfold QPhase.EqQ
      change ((((y 0).val * (y 1).val : Nat) : Int) * (p : Int) + (-0) * (p : Int)) * (p : Int) =
             (((y 0).val * (y 1).val : Nat) : Int) * ((p * p : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    have hd1 : ∀ y : Vec p 3, (y 1).val = 0 → (y 2).val = 0 →
        QPhase.EqMod1 (delta hp.pos (vecBasis hp.pos 1) (delta hp.pos (vecBasis hp.pos 2) (cczPhase hp.pos)) y)
          (QPhase.mkFrac ((y 0).val : Int) p hp.pos) := by
      intro y hy1 hy2; unfold delta
      have h0 : (vecAdd hp.pos y (vecBasis hp.pos 1) 0).val = (y 0).val := by
        simp [vecAdd, vecBasis, Nat.mod_eq_of_lt (y 0).isLt]
      have h1 : (vecAdd hp.pos y (vecBasis hp.pos 1) 1).val = 1 := by
        simp [vecAdd, vecBasis, hy1, Nat.mod_eq_of_lt h1lt]
      have h2 : (vecAdd hp.pos y (vecBasis hp.pos 1) 2).val = 0 := by
        simp [vecAdd, vecBasis, hy2]
      refine QPhase.eqMod1_trans (QPhase.eqMod1_sub_congr (hd2 _ h2) (hd2 _ hy2)) ?_
      rw [h0, h1, hy1, Nat.mul_one, Nat.mul_zero]
      apply QPhase.eqMod1_of_eqQ; unfold QPhase.EqQ
      change ((y 0).val * (p : Int) + (-0) * (p : Int)) * (p : Int) = (y 0).val * ((p * p : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    unfold delta
    have h00 : (vecAdd hp.pos (vecZero p 3 hp.pos) (vecBasis hp.pos 0) 0).val = 1 := by
      simp [vecAdd, vecZero, vecBasis, Nat.mod_eq_of_lt h1lt]
    have h01 : (vecAdd hp.pos (vecZero p 3 hp.pos) (vecBasis hp.pos 0) 1).val = 0 := by
      simp [vecAdd, vecZero, vecBasis]
    have h02 : (vecAdd hp.pos (vecZero p 3 hp.pos) (vecBasis hp.pos 0) 2).val = 0 := by
      simp [vecAdd, vecZero, vecBasis]
    refine QPhase.eqMod1_trans (QPhase.eqMod1_sub_congr (hd1 _ h01 h02) (hd1 _ rfl rfl)) ?_
    rw [h00]; change QPhase.EqMod1 (QPhase.mkFrac 1 p hp.pos - QPhase.mkFrac 0 p hp.pos) _
    apply QPhase.eqMod1_of_eqQ; unfold QPhase.EqQ
    change ((1 : Int) * (p : Int) + (-0) * (p : Int)) * (p : Int) = (1 : Int) * ((p * p : Nat) : Int)
    simp only [Int.natCast_mul]; grind
  have hccz_rep : ∀ (i j : Fin 3), i ≠ j →
      QPhase.EqMod1
        (delta hp.pos (vecBasis hp.pos i) (delta hp.pos (vecBasis hp.pos i) (delta hp.pos (vecBasis hp.pos j) (cczPhase hp.pos))) (vecZero p 3 hp.pos))
        0 := by
    intro i j hne
    -- At EVERY subset of `{e_i, e_i, e_j}`, the third coordinate `k ∉ {i, j}` is `0`, so `cczPhase` is `0` at ALL 8 points!!
    have hthird : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hne
      | ⟨0, _⟩, ⟨1, _⟩ => exact ⟨2, fun h => by have := congrArg Fin.val h; simp at this, fun h => by have := congrArg Fin.val h; simp at this⟩
      | ⟨0, _⟩, ⟨2, _⟩ => exact ⟨1, fun h => by have := congrArg Fin.val h; simp at this, fun h => by have := congrArg Fin.val h; simp at this⟩
      | ⟨1, _⟩, ⟨0, _⟩ => exact ⟨2, fun h => by have := congrArg Fin.val h; simp at this, fun h => by have := congrArg Fin.val h; simp at this⟩
      | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hne
      | ⟨1, _⟩, ⟨2, _⟩ => exact ⟨0, fun h => by have := congrArg Fin.val h; simp at this, fun h => by have := congrArg Fin.val h; simp at this⟩
      | ⟨2, _⟩, ⟨0, _⟩ => exact ⟨1, fun h => by have := congrArg Fin.val h; simp at this, fun h => by have := congrArg Fin.val h; simp at this⟩
      | ⟨2, _⟩, ⟨1, _⟩ => exact ⟨0, fun h => by have := congrArg Fin.val h; simp at this, fun h => by have := congrArg Fin.val h; simp at this⟩
      | ⟨2, _⟩, ⟨2, _⟩ => exact absurd rfl hne
    obtain ⟨k, hki, hkj⟩ := hthird
    have hccz_k0 : ∀ y : Vec p 3, (y k).val = 0 → QPhase.EqMod1 (cczPhase hp.pos y) 0 := by
      intro y hyk; unfold cczPhase
      have hprod0 : (y ⟨0, by omega⟩).val * (y ⟨1, by omega⟩).val * (y ⟨2, by omega⟩).val = 0 := by
        match k with
        | ⟨0, _⟩ => change (y ⟨0, by omega⟩).val = 0 at hyk; rw [hyk]; simp
        | ⟨1, _⟩ => change (y ⟨1, by omega⟩).val = 0 at hyk; rw [hyk]; simp
        | ⟨2, _⟩ => change (y ⟨2, by omega⟩).val = 0 at hyk; rw [hyk]; simp
      rw [hprod0]; apply QPhase.eqMod1_of_eqQ; unfold QPhase.EqQ; change (0 : Int) * 1 = 0 * (p : Int); simp
    have hstep0 : ∀ y : Vec p 3, (y k).val = 0 →
        (vecAdd hp.pos y (vecBasis hp.pos i) k).val = 0 ∧ (vecAdd hp.pos y (vecBasis hp.pos j) k).val = 0 := by
      intro y hyk
      constructor <;> simp [vecAdd, vecBasis, hki, hkj, hyk]
    have h00 : (vecZero p 3 hp.pos k).val = 0 := rfl
    have h_d1 : ∀ y : Vec p 3, (y k).val = 0 →
        QPhase.EqMod1 (delta hp.pos (vecBasis hp.pos j) (cczPhase hp.pos) y) 0 := by
      intro y hyk; unfold delta
      exact QPhase.eqMod1_trans (QPhase.eqMod1_sub_congr (hccz_k0 _ (hstep0 y hyk).2) (hccz_k0 _ hyk)) (QPhase.eqMod1_sub_self 0)
    have h_d2 : ∀ y : Vec p 3, (y k).val = 0 →
        QPhase.EqMod1 (delta hp.pos (vecBasis hp.pos i) (delta hp.pos (vecBasis hp.pos j) (cczPhase hp.pos)) y) 0 := by
      intro y hyk; unfold delta
      exact QPhase.eqMod1_trans (QPhase.eqMod1_sub_congr (h_d1 _ (hstep0 y hyk).1) (h_d1 _ hyk)) (QPhase.eqMod1_sub_self 0)
    unfold delta
    exact QPhase.eqMod1_trans (QPhase.eqMod1_sub_congr (h_d2 _ (hstep0 _ h00).1) (h_d2 _ h00)) (QPhase.eqMod1_sub_self 0)
  -- Helper: extract `S % p = r` from `QPhase.EqMod1 (mkFrac r p) (mkFrac S p)` (for `r < p`)!
  have hmod_extract : ∀ (S r : Nat), r < p →
      QPhase.EqMod1 (QPhase.mkFrac (r : Int) p hp.pos) (QPhase.mkFrac (S : Int) p hp.pos) → S % p = r := by
    intro S r hr hEq
    obtain ⟨z, hz⟩ := hEq
    change (r : Int) * (p : Int) - (S : Int) * (p : Int) = z * ((p : Int) * (p : Int)) at hz
    have hdiv : (S : Int) - (r : Int) = (-z) * (p : Int) := by
      have hp_ne : (p : Int) ≠ 0 := by omega
      apply Int.eq_of_mul_eq_mul_right hp_ne; grind
    have hdm := Nat.div_add_mod S p
    have hc : ((p * (S / p) + S % p : Nat) : Int) = (S : Int) := congrArg Nat.cast hdm
    simp only [Int.natCast_add, Int.natCast_mul] at hc
    have hdiff : ((S % p : Nat) : Int) - (r : Int) = ((-z) - ((S / p : Nat) : Int)) * (p : Int) := by grind
    generalize (-z) - ((S / p : Nat) : Int) = w at hdiff
    have hlt := Nat.mod_lt S hp.pos
    have hw0 : w = 0 := by
      by_cases hwp : w ≥ 1
      · have : w * (p : Int) ≥ 1 * (p : Int) := Int.mul_le_mul_of_nonneg_right hwp (by omega); omega
      · by_cases hwn : w ≤ -1
        · have : w * (p : Int) ≤ (-1) * (p : Int) := Int.mul_le_mul_of_nonneg_right hwn (by omega); omega
        · omega
    rw [hw0] at hdiff; omega
  -- Extract all 7 equations and apply `seven_eq_obstruction_mod3`!
  let a : Fin 3 → Nat := fun m => (N m 0).val
  let b : Fin 3 → Nat := fun m => (N m 1).val
  let c : Fin 3 → Nat := fun m => (N m 2).val
  have h111 : (lam 0 * a 0 * b 0 * c 0 + lam 1 * a 1 * b 1 * c 1 + lam 2 * a 2 * b 2 * c 2) % p = 1 :=
    hmod_extract _ 1 (by omega) (QPhase.eqMod1_trans (QPhase.eqMod1_symm hccz_111) (hmixed_eq 0 1 2 (by decide)))
  have h0eq : ∀ i j : Fin 3, i ≠ j →
      (lam 0 * (N 0 i).val * (N 0 i).val * (N 0 j).val +
       lam 1 * (N 1 i).val * (N 1 i).val * (N 1 j).val +
       lam 2 * (N 2 i).val * (N 2 i).val * (N 2 j).val) % p = 0 := by
    intro i j hne
    have h0q : QPhase.EqMod1 (QPhase.mkFrac (0 : Int) p hp.pos) 0 :=
      QPhase.eqMod1_of_eqQ (by unfold QPhase.EqQ; change (0 : Int) * 1 = 0 * (p : Int); simp)
    exact hmod_extract _ 0 hp.pos
      (QPhase.eqMod1_trans h0q (QPhase.eqMod1_trans (QPhase.eqMod1_symm (hccz_rep i j hne))
        (hmixed_eq i i j (fun ⟨_, h⟩ => hne h))))
  have hswap_mul : ∀ x y z w : Nat, x * y * y * z = x * z * y * y → x * y * y * z = x * z * y * y := fun _ _ _ _ h => h
  have h210 := h0eq 0 1 (by decide)
  have h120 : (lam 0 * a 0 * b 0 * b 0 + lam 1 * a 1 * b 1 * b 1 + lam 2 * a 2 * b 2 * b 2) % p = 0 := by
    have h := h0eq 1 0 (by decide)
    have hr : ∀ m : Fin 3, lam m * a m * b m * b m = lam m * (N m 1).val * (N m 1).val * (N m 0).val := by
      intro m; dsimp only [a, b]; grind
    rw [hr 0, hr 1, hr 2]; exact h
  have h201 := h0eq 0 2 (by decide)
  have h102 : (lam 0 * a 0 * c 0 * c 0 + lam 1 * a 1 * c 1 * c 1 + lam 2 * a 2 * c 2 * c 2) % p = 0 := by
    have h := h0eq 2 0 (by decide)
    have hr : ∀ m : Fin 3, lam m * a m * c m * c m = lam m * (N m 2).val * (N m 2).val * (N m 0).val := by
      intro m; dsimp only [a, c]; grind
    rw [hr 0, hr 1, hr 2]; exact h
  have h021 := h0eq 1 2 (by decide)
  have h012 : (lam 0 * b 0 * c 0 * c 0 + lam 1 * b 1 * c 1 * c 1 + lam 2 * b 2 * c 2 * c 2) % p = 0 := by
    have h := h0eq 2 1 (by decide)
    have hr : ∀ m : Fin 3, lam m * b m * c m * c m = lam m * (N m 2).val * (N m 2).val * (N m 1).val := by
      intro m; dsimp only [b, c]; grind
    rw [hr 0, hr 1, hr 2]; exact h
  exact ⟨lam, h111, h210, h120, h201, h102, h021, h012⟩

/--
**Theorem 3d (Modulo-3 Phase Transition — Negative Branch: `p = 3` or `p ≡ 2 (mod 3) ⇒ r_{ab}(CCZ_p) ≥ 4`)**:
For `p = 3` and **every prime `p ≡ 2 (mod 3)`**, NO 3-ancilla level-3 Eq. (119) decomposition of
`CCZ_p` exists! Combined with Theorem 3b (`r_{nonab}(CCZ_p) = 3`) and Theorem 3e (`r_{ab}(CCZ_p) ≤ 4`),
this establishes the **exact strict separation** `r_{ab}(CCZ_p) = 4 > 3 = r_{nonab}(CCZ_p)` whenever
`p = 3` or `p ≡ 2 (mod 3)`, contrasting sharply with Theorem 3c + 3f (`r_{ab}(CCZ_p) = 3` for `p ≡ 1 (mod 3)`).
-/
theorem ccz_mod3_obstruction {p : Nat} (hp : IsPrime p) (hmod : p = 3 ∨ p % 3 = 2)
    (c0 : QPhase) (N : Fin 3 → Vec p 3) (f_std f_anc : Fin 3 → Vec p 1 → QPhase)
    (hf_std : ∀ i : Fin 3, InDiagClifford p 1 hp.pos 3 (f_std i))
    (hf_anc : ∀ b : Fin 3, InDiagClifford p 1 hp.pos 3 (f_anc b))
    (hdecomp : ∀ x : Vec p 3,
      QPhase.EqMod1 (cczPhase hp.pos x)
        (c0 + QPhase.sumList (List.finRange 3) (fun i => f_std i (fun _ => x i)) +
              QPhase.sumList (List.finRange 3) (fun b => f_anc b (fun _ => vecDot hp.pos (N b) x)))) :
    False := by
  obtain ⟨lam, h111, h210, h120, h201, h102, h021, h012⟩ :=
    ccz_3anc_extract_seven_eqs hp c0 N f_std f_anc hf_std hf_anc hdecomp
  exact seven_eq_obstruction_mod3 hp hmod lam (fun m => (N m 0).val) (fun m => (N m 1).val) (fun m => (N m 2).val)
    h111 h210 h120 h201 h102 h021 h012

/-!
## 6. Complete Exact Dichotomy: Universal 4-Ancilla Upper Bound (`T3e`), Universal 2-Ancilla Obstruction (`T3f`), and Affine-Shift Mod-3 Obstruction (`T3g`)
-/

private theorem pol4_lin_aux (P X Y Z inv24 q24 c0 c1 c2 c3 k1 k2 k3 a0 a1 a2 a3 b0 b1 b2 b3 : Int)
    (h24 : 24 * inv24 - 1 = q24 * P)
    (e0 : a0 - b0 = c0 * P)
    (e1 : a1 - b1 = (c1 + k1) * P)
    (e2 : a2 - b2 = (c2 + k2) * P)
    (e3 : a3 - b3 = (c3 + k3) * P)
    (e4 : b0 + b1 - b2 - b3 = 24 * X * Y * Z) :
    X * Y * Z - (inv24 * a0 + inv24 * a1 + (-inv24) * a2 + (-inv24) * a3) =
    (-(q24 * X * Y * Z + inv24 * (c0 + c1 - c2 - c3 + k1 - k2 - k3))) * P := by
  grind

private theorem pol4_alg_aux (P X Y Z L0 L1 L2 L3 inv24 q24 c0 c1 c2 c3 : Int)
    (h24 : 24 * inv24 - 1 = q24 * P)
    (h0 : L0 ^ 3 - (X + Y + Z) ^ 3 = c0 * P)
    (h1 : L1 ^ 3 - (X + (P - 1) * Y + (P - 1) * Z) ^ 3 = c1 * P)
    (h2 : L2 ^ 3 - (X + Y + (P - 1) * Z) ^ 3 = c2 * P)
    (h3 : L3 ^ 3 - (X + (P - 1) * Y + Z) ^ 3 = c3 * P) :
    ∃ K : Int, X * Y * Z - (inv24 * L0 ^ 3 + inv24 * L1 ^ 3 + (-inv24) * L2 ^ 3 + (-inv24) * L3 ^ 3) = K * P := by
  have hid : (X + Y + Z) ^ 3 + (X - Y - Z) ^ 3 - (X + Y - Z) ^ 3 - (X - Y + Z) ^ 3 = 24 * X * Y * Z := by
    grind
  have h1p : ∃ k1 : Int, (X + (P - 1) * Y + (P - 1) * Z) ^ 3 - (X - Y - Z) ^ 3 = k1 * P := by
    refine ⟨(Y + Z) * ((X + (P - 1) * Y + (P - 1) * Z) ^ 2 + (X + (P - 1) * Y + (P - 1) * Z) * (X - Y - Z) + (X - Y - Z) ^ 2), ?_⟩
    grind
  have h2p : ∃ k2 : Int, (X + Y + (P - 1) * Z) ^ 3 - (X + Y - Z) ^ 3 = k2 * P := by
    refine ⟨Z * ((X + Y + (P - 1) * Z) ^ 2 + (X + Y + (P - 1) * Z) * (X + Y - Z) + (X + Y - Z) ^ 2), ?_⟩
    grind
  have h3p : ∃ k3 : Int, (X + (P - 1) * Y + Z) ^ 3 - (X - Y + Z) ^ 3 = k3 * P := by
    refine ⟨Y * ((X + (P - 1) * Y + Z) ^ 2 + (X + (P - 1) * Y + Z) * (X - Y + Z) + (X - Y + Z) ^ 2), ?_⟩
    grind
  obtain ⟨k1, hk1⟩ := h1p
  obtain ⟨k2, hk2⟩ := h2p
  obtain ⟨k3, hk3⟩ := h3p
  refine ⟨-(q24 * X * Y * Z + inv24 * (c0 + c1 - c2 - c3 + k1 - k2 - k3)), ?_⟩
  exact pol4_lin_aux P X Y Z inv24 q24 c0 c1 c2 c3 k1 k2 k3
    (L0 ^ 3) (L1 ^ 3) (L2 ^ 3) (L3 ^ 3)
    ((X + Y + Z) ^ 3) ((X - Y - Z) ^ 3) ((X + Y - Z) ^ 3) ((X - Y + Z) ^ 3)
    h24 h0 (by grind) (by grind) (by grind) hid

private theorem finRange_four :
    List.finRange 4 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩] := rfl

private theorem finRange_two :
    List.finRange 2 = [⟨0, by omega⟩, ⟨1, by omega⟩] := rfl

private theorem mkFrac_add_eqMod1 (a b : Int) (d : Nat) (hd : d > 0) :
    QPhase.EqMod1 (QPhase.mkFrac a d hd + QPhase.mkFrac b d hd) (QPhase.mkFrac (a + b) d hd) := by
  apply QPhase.eqMod1_of_eqQ; unfold QPhase.EqQ
  change (a * (d : Int) + b * (d : Int)) * (d : Int) = (a + b) * ((d * d : Nat) : Int)
  simp only [Int.natCast_mul]; grind

private theorem p2_eighth_level3 (s : Int) :
    InDiagClifford 2 1 (by omega) 3 (fun u => QPhase.mkFrac (s * ((u ⟨0, by omega⟩).val : Int)) 8 (by omega)) := by
  let a1 : Vec 2 1 := fun _ => ⟨1, by omega⟩
  have hL : InDiagClifford 2 1 isPrime_two.pos 3 (binomPhase isPrime_two.pos a1 3) :=
    inDiagClifford_binomPhase isPrime_two 3 3 a1 (by omega) (by unfold multiDeg; simp [sumNat, a1])
  refine inDiagClifford_congr ?_ (inDiagClifford_zsmul s hL)
  intro u
  have hbp : binomProd u a1 = (u ⟨0, by omega⟩).val := by unfold binomProd; simp [prodNat, a1, binom_one]
  apply QPhase.eqMod1_of_eqQ; unfold binomPhase QPhase.zsmul QPhase.EqQ
  dsimp only; rw [hbp]; rfl

private theorem p3_cube_ninth_level3 (s : Int) :
    InDiagClifford 3 1 (by omega) 3 (fun u => QPhase.mkFrac (s * (((u ⟨0, by omega⟩).val : Int) ^ 3)) 9 (by omega)) := by
  -- For `u ∈ {0, 1, 2}`: `u^3 / 9 = u / 9 + 2 * C(u, 2) / 3 = binomPhase(a=1, r=2) + 2 * binomPhase(a=2, r=1)`!
  have hp3 : IsPrime 3 :=
    ⟨by omega, fun d hdvd => by
      have hle := Nat.le_of_dvd (by omega) hdvd
      have hpos : d ≥ 1 := Nat.pos_of_dvd_of_pos hdvd (by omega)
      rcases hdvd with ⟨k, hk⟩
      have : d = 1 ∨ d = 2 ∨ d = 3 := by omega
      rcases this with rfl | rfl | rfl <;> omega⟩
  let a1 : Vec 3 1 := fun _ => ⟨1, by omega⟩
  let a2 : Vec 3 1 := fun _ => ⟨2, by omega⟩
  have hL1 : InDiagClifford 3 1 hp3.pos 3 (binomPhase hp3.pos a1 2) :=
    inDiagClifford_binomPhase hp3 3 2 a1 (by omega) (by unfold multiDeg; simp [sumNat, a1])
  have hL2 : InDiagClifford 3 1 hp3.pos 3 (binomPhase hp3.pos a2 1) :=
    inDiagClifford_binomPhase hp3 3 1 a2 (by omega) (by unfold multiDeg; simp [sumNat, a2])
  have hcomb := inDiagClifford_zsmul s (inDiagClifford_add hL1 (inDiagClifford_zsmul 2 hL2))
  refine inDiagClifford_congr ?_ hcomb
  intro u
  have hbp1 : binomProd u a1 = (u ⟨0, by omega⟩).val := by unfold binomProd; simp [prodNat, a1, binom_one]
  have hbp2 : binomProd u a2 = binom (u ⟨0, by omega⟩).val 2 := by unfold binomProd; simp [prodNat, a2]
  have hlt := (u ⟨0, by omega⟩).isLt
  have hid : (((u ⟨0, by omega⟩).val : Int) ^ 3) =
      ((u ⟨0, by omega⟩).val : Int) + 6 * (binom (u ⟨0, by omega⟩).val 2 : Int) := by
    have hv : (u ⟨0, by omega⟩).val = 0 ∨ (u ⟨0, by omega⟩).val = 1 ∨ (u ⟨0, by omega⟩).val = 2 := by omega
    rcases hv with h | h | h <;> rw [h] <;> decide
  apply QPhase.eqMod1_of_eqQ; unfold binomPhase QPhase.zsmul QPhase.EqQ
  dsimp only; rw [hbp1, hbp2]
  change (s * (((u ⟨0, by omega⟩).val : Int) * ((3 ^ 1 : Nat) : Int) +
              (2 * (binom (u ⟨0, by omega⟩).val 2 : Int)) * ((3 ^ 2 : Nat) : Int))) * 9 =
         (s * (((u ⟨0, by omega⟩).val : Int) ^ 3)) * ((3 ^ 2 * 3 ^ 1 : Nat) : Int)
  grind

private theorem mkFrac_sum7_eqMod1 (A0 A1 A2 B0 B1 B2 B3 : Int) (d : Nat) (hd : d > 0) :
    QPhase.EqMod1
      ((QPhase.mkFrac A0 d hd + (QPhase.mkFrac A1 d hd + (QPhase.mkFrac A2 d hd + 0))) +
       (QPhase.mkFrac B0 d hd + (QPhase.mkFrac B1 d hd + (QPhase.mkFrac B2 d hd + (QPhase.mkFrac B3 d hd + 0)))))
      (QPhase.mkFrac (A0 + A1 + A2 + B0 + B1 + B2 + B3) d hd) := by
  have hz : QPhase.EqMod1 (0 : QPhase) (QPhase.mkFrac 0 d hd) :=
    QPhase.eqMod1_of_eqQ (by unfold QPhase.EqQ; change (0 : Int) * (d : Int) = 0 * 1; simp)
  have hA2 := QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (QPhase.eqMod1_refl _) hz) (mkFrac_add_eqMod1 A2 0 d hd)
  have hA1 := QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (QPhase.eqMod1_refl (QPhase.mkFrac A1 d hd)) hA2) (mkFrac_add_eqMod1 A1 (A2 + 0) d hd)
  have hA := QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (QPhase.eqMod1_refl (QPhase.mkFrac A0 d hd)) hA1) (mkFrac_add_eqMod1 A0 (A1 + (A2 + 0)) d hd)
  have hB3 := QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (QPhase.eqMod1_refl _) hz) (mkFrac_add_eqMod1 B3 0 d hd)
  have hB2 := QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (QPhase.eqMod1_refl (QPhase.mkFrac B2 d hd)) hB3) (mkFrac_add_eqMod1 B2 (B3 + 0) d hd)
  have hB1 := QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (QPhase.eqMod1_refl (QPhase.mkFrac B1 d hd)) hB2) (mkFrac_add_eqMod1 B1 (B2 + (B3 + 0)) d hd)
  have hB := QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (QPhase.eqMod1_refl (QPhase.mkFrac B0 d hd)) hB1) (mkFrac_add_eqMod1 B0 (B1 + (B2 + (B3 + 0))) d hd)
  refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr hA hB) (QPhase.eqMod1_trans (mkFrac_add_eqMod1 _ _ d hd) ?_)
  apply QPhase.eqMod1_of_eqQ; unfold QPhase.EqQ; grind

/--
**Theorem 3e (Universal 4-Ancilla Upper Bound `r_{ab}(CCZ_p) ≤ 4` for ALL primes `p`)**:
Every prime qudit dimension `p` admits a 4-ancilla level-3 abelian decomposition of `CCZ_p`:
- For `p = 2`: binary Walsh–Radon inclusion–exclusion over `ℤ / 8ℤ` (single-qubit `T/T†`).
- For `p = 3`: ternary cubic inclusion–exclusion over `ℤ / 9ℤ`:
  `xyz / 3 ≡ (1/9) [-x³ - y³ - z³ + (x+y)³ + (x+z)³ + (y+z)³ - (x+y+z)³] (mod 1)`.
- For every prime `p ≥ 5`: symmetric 4-ancilla polarization over `𝔽_p` (ZERO standard-site gates!):
  `xyz / p ≡ (24⁻¹ / p) [(x+y+z)³ + (x-y-z)³ - (x+y-z)³ - (x-y+z)³] (mod 1)`.
-/
theorem ccz_four_ancilla_upper {p : Nat} (hp : IsPrime p) :
    ∃ (N : Fin 4 → Vec p 3) (f_std : Fin 3 → Vec p 1 → QPhase) (f_anc : Fin 4 → Vec p 1 → QPhase),
      (∀ i : Fin 3, InDiagClifford p 1 hp.pos 3 (f_std i)) ∧
      (∀ b : Fin 4, InDiagClifford p 1 hp.pos 3 (f_anc b)) ∧
      ∀ x : Vec p 3,
        QPhase.EqMod1 (cczPhase hp.pos x)
          (QPhase.sumList (List.finRange 3) (fun i => f_std i (fun _ => x i)) +
           QPhase.sumList (List.finRange 4) (fun b => f_anc b (fun _ => vecDot hp.pos (N b) x))) := by
  have hp2 := hp.1
  by_cases h2 : p = 2
  · subst h2
    let N : Fin 4 → Vec 2 3 := fun b i =>
      if b.val = 0 then if i.val = 2 then ⟨0, by omega⟩ else ⟨1, by omega⟩
      else if b.val = 1 then if i.val = 1 then ⟨0, by omega⟩ else ⟨1, by omega⟩
      else if b.val = 2 then if i.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
      else ⟨1, by omega⟩
    let f_std : Fin 3 → Vec 2 1 → QPhase := fun _ u => QPhase.mkFrac (1 * ((u ⟨0, by omega⟩).val : Int)) 8 (by omega)
    let f_anc : Fin 4 → Vec 2 1 → QPhase := fun b u =>
      if b.val < 3 then QPhase.mkFrac ((-1) * ((u ⟨0, by omega⟩).val : Int)) 8 (by omega)
      else QPhase.mkFrac (1 * ((u ⟨0, by omega⟩).val : Int)) 8 (by omega)
    refine ⟨N, f_std, f_anc, fun _ => p2_eighth_level3 1, fun b => ?_, fun x => ?_⟩
    · dsimp only [f_anc]; by_cases hb : b.val < 3 <;> simp only [hb, ↓reduceIte]
      · exact p2_eighth_level3 (-1)
      · exact p2_eighth_level3 1
    · rw [finRange_three, finRange_four]; simp only [QPhase.sumList]
      dsimp only [f_std, f_anc]
      refine QPhase.eqMod1_trans ?_ (QPhase.eqMod1_symm (mkFrac_sum7_eqMod1 _ _ _ _ _ _ _ 8 (by omega)))
      have hfin2 : ∀ (x0 x1 x2 : Fin 2),
          (4 * (x0.val * x1.val * x2.val : Int) -
           (1 * (x0.val : Int) + 1 * (x1.val : Int) + 1 * (x2.val : Int) +
            (-1) * (((x0.val + x1.val) % 2 : Nat) : Int) +
            (-1) * (((x0.val + x2.val) % 2 : Nat) : Int) +
            (-1) * (((x1.val + x2.val) % 2 : Nat) : Int) +
            1 * (((x0.val + x1.val + x2.val) % 2 : Nat) : Int))) % 8 = 0 := by decide
      have hmod := hfin2 (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩)
      have hdot0 : (vecDot (by omega : 2 > 0) (N ⟨0, by omega⟩) x).val = ((x ⟨0, by omega⟩).val + (x ⟨1, by omega⟩).val) % 2 := by
        dsimp only [vecDot, N]; simp [sumNat]
      have hdot1 : (vecDot (by omega : 2 > 0) (N ⟨1, by omega⟩) x).val = ((x ⟨0, by omega⟩).val + (x ⟨2, by omega⟩).val) % 2 := by
        dsimp only [vecDot, N]; simp [sumNat]
      have hdot2 : (vecDot (by omega : 2 > 0) (N ⟨2, by omega⟩) x).val = ((x ⟨1, by omega⟩).val + (x ⟨2, by omega⟩).val) % 2 := by
        dsimp only [vecDot, N]; simp [sumNat]
      have hdot3 : (vecDot (by omega : 2 > 0) (N ⟨3, by omega⟩) x).val = ((x ⟨0, by omega⟩).val + (x ⟨1, by omega⟩).val + (x ⟨2, by omega⟩).val) % 2 := by
        dsimp only [vecDot, N]; simp [sumNat, Nat.add_assoc]
      let S : Int := 1 * ((x ⟨0, by omega⟩).val : Int) + 1 * ((x ⟨1, by omega⟩).val : Int) + 1 * ((x ⟨2, by omega⟩).val : Int) +
           (-1) * ((vecDot (by omega : 2 > 0) (N ⟨0, by omega⟩) x).val : Int) +
           (-1) * ((vecDot (by omega : 2 > 0) (N ⟨1, by omega⟩) x).val : Int) +
           (-1) * ((vecDot (by omega : 2 > 0) (N ⟨2, by omega⟩) x).val : Int) +
           1 * ((vecDot (by omega : 2 > 0) (N ⟨3, by omega⟩) x).val : Int)
      have hnum : (4 * ((x ⟨0, by omega⟩).val * (x ⟨1, by omega⟩).val * (x ⟨2, by omega⟩).val : Int) - S) % 8 = 0 := by
        dsimp only [S]; rw [hdot0, hdot1, hdot2, hdot3]; exact hmod
      have hdm := Int.mul_ediv_add_emod (4 * ((x ⟨0, by omega⟩).val * (x ⟨1, by omega⟩).val * (x ⟨2, by omega⟩).val : Int) - S) 8
      rw [hnum, Int.add_zero] at hdm
      refine ⟨(4 * ((x ⟨0, by omega⟩).val * (x ⟨1, by omega⟩).val * (x ⟨2, by omega⟩).val : Int) - S) / 8, ?_⟩
      unfold cczPhase; dsimp only [QPhase.mkFrac]
      change (((x ⟨0, by omega⟩).val * (x ⟨1, by omega⟩).val * (x ⟨2, by omega⟩).val : Nat) : Int) * 8 - S * 2 =
             ((4 * ((x ⟨0, by omega⟩).val * (x ⟨1, by omega⟩).val * (x ⟨2, by omega⟩).val : Int) - S) / 8) * (2 * 8)
      simp only [Int.natCast_mul]; grind
  · by_cases h3 : p = 3
    · subst h3
      let N : Fin 4 → Vec 3 3 := fun b i =>
        if b.val = 0 then if i.val = 2 then ⟨0, by omega⟩ else ⟨1, by omega⟩
        else if b.val = 1 then if i.val = 1 then ⟨0, by omega⟩ else ⟨1, by omega⟩
        else if b.val = 2 then if i.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
        else ⟨1, by omega⟩
      let f_std : Fin 3 → Vec 3 1 → QPhase := fun _ u =>
        QPhase.mkFrac ((-1) * (((u ⟨0, by omega⟩).val : Int) ^ 3)) 9 (by omega)
      let f_anc : Fin 4 → Vec 3 1 → QPhase := fun b u =>
        if b.val < 3 then QPhase.mkFrac (1 * (((u ⟨0, by omega⟩).val : Int) ^ 3)) 9 (by omega)
        else QPhase.mkFrac ((-1) * (((u ⟨0, by omega⟩).val : Int) ^ 3)) 9 (by omega)
      refine ⟨N, f_std, f_anc, fun _ => p3_cube_ninth_level3 (-1), fun b => ?_, fun x => ?_⟩
      · dsimp only [f_anc]; by_cases hb : b.val < 3 <;> simp only [hb, ↓reduceIte]
        · exact p3_cube_ninth_level3 1
        · exact p3_cube_ninth_level3 (-1)
      · rw [finRange_three, finRange_four]; simp only [QPhase.sumList]
        dsimp only [f_std, f_anc]
        refine QPhase.eqMod1_trans ?_ (QPhase.eqMod1_symm (mkFrac_sum7_eqMod1 _ _ _ _ _ _ _ 9 (by omega)))
        have hfin3 : ∀ (x0 x1 x2 : Fin 3),
            (3 * (x0.val * x1.val * x2.val : Int) -
             ((-1) * ((x0.val : Int) ^ 3) + (-1) * ((x1.val : Int) ^ 3) + (-1) * ((x2.val : Int) ^ 3) +
              1 * ((((x0.val + x1.val) % 3 : Nat) : Int) ^ 3) +
              1 * ((((x0.val + x2.val) % 3 : Nat) : Int) ^ 3) +
              1 * ((((x1.val + x2.val) % 3 : Nat) : Int) ^ 3) +
              (-1) * ((((x0.val + x1.val + x2.val) % 3 : Nat) : Int) ^ 3))) % 9 = 0 := by decide
        have hmod := hfin3 (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩)
        have hdot0 : (vecDot (by omega : 3 > 0) (N ⟨0, by omega⟩) x).val = ((x ⟨0, by omega⟩).val + (x ⟨1, by omega⟩).val) % 3 := by
          dsimp only [vecDot, N]; simp [sumNat]
        have hdot1 : (vecDot (by omega : 3 > 0) (N ⟨1, by omega⟩) x).val = ((x ⟨0, by omega⟩).val + (x ⟨2, by omega⟩).val) % 3 := by
          dsimp only [vecDot, N]; simp [sumNat]
        have hdot2 : (vecDot (by omega : 3 > 0) (N ⟨2, by omega⟩) x).val = ((x ⟨1, by omega⟩).val + (x ⟨2, by omega⟩).val) % 3 := by
          dsimp only [vecDot, N]; simp [sumNat]
        have hdot3 : (vecDot (by omega : 3 > 0) (N ⟨3, by omega⟩) x).val = ((x ⟨0, by omega⟩).val + (x ⟨1, by omega⟩).val + (x ⟨2, by omega⟩).val) % 3 := by
          dsimp only [vecDot, N]; simp [sumNat, Nat.add_assoc]
        let S : Int :=
            (-1) * (((x ⟨0, by omega⟩).val : Int) ^ 3) + (-1) * (((x ⟨1, by omega⟩).val : Int) ^ 3) +
            (-1) * (((x ⟨2, by omega⟩).val : Int) ^ 3) +
            1 * (((vecDot (by omega : 3 > 0) (N ⟨0, by omega⟩) x).val : Int) ^ 3) +
            1 * (((vecDot (by omega : 3 > 0) (N ⟨1, by omega⟩) x).val : Int) ^ 3) +
            1 * (((vecDot (by omega : 3 > 0) (N ⟨2, by omega⟩) x).val : Int) ^ 3) +
            (-1) * (((vecDot (by omega : 3 > 0) (N ⟨3, by omega⟩) x).val : Int) ^ 3)
        have hnum : (3 * ((x ⟨0, by omega⟩).val * (x ⟨1, by omega⟩).val * (x ⟨2, by omega⟩).val : Int) - S) % 9 = 0 := by
          dsimp only [S]; rw [hdot0, hdot1, hdot2, hdot3]; exact hmod
        have hdm := Int.mul_ediv_add_emod (3 * ((x ⟨0, by omega⟩).val * (x ⟨1, by omega⟩).val * (x ⟨2, by omega⟩).val : Int) - S) 9
        rw [hnum, Int.add_zero] at hdm
        refine ⟨(3 * ((x ⟨0, by omega⟩).val * (x ⟨1, by omega⟩).val * (x ⟨2, by omega⟩).val : Int) - S) / 9, ?_⟩
        unfold cczPhase; dsimp only [QPhase.mkFrac]
        change (((x ⟨0, by omega⟩).val * (x ⟨1, by omega⟩).val * (x ⟨2, by omega⟩).val : Nat) : Int) * 9 - S * 3 =
               ((3 * ((x ⟨0, by omega⟩).val * (x ⟨1, by omega⟩).val * (x ⟨2, by omega⟩).val : Int) - S) / 9) * (3 * 9)
        simp only [Int.natCast_mul]; grind
    · have hp5 : p ≥ 5 := by
        by_cases hlt : p < 5
        · have : p = 4 := by omega
          subst this; rcases hp.2 2 (by decide) with h | h <;> omega
        · omega
      have h24_nz : 24 % p ≠ 0 := by
        intro h0
        have hdvd : p ∣ 24 := Nat.dvd_of_mod_eq_zero h0
        have hfac : 24 = 2 * (2 * (2 * 3)) := rfl
        rw [hfac] at hdvd
        rcases hp.dvd_mul hdvd with h | h1
        · have := Nat.le_of_dvd (by omega) h; omega
        · rcases hp.dvd_mul h1 with h | h2
          · have := Nat.le_of_dvd (by omega) h; omega
          · rcases hp.dvd_mul h2 with h | h <;> (have := Nat.le_of_dvd (by omega) h; omega)
      let inv24 : Nat := modInv p (24 % p)
      have hinv24 := modInv_spec hp (by omega : 24 % p > 0) (Nat.mod_lt 24 hp.pos)
      have h24_inv : (24 * inv24) % p = 1 := by
        have h := hinv24.2; rw [Nat.mul_mod] at h ⊢; rwa [Nat.mod_mod] at h
      have hcubic_lvl : ∀ (c : Int),
          InDiagClifford p 1 hp.pos 3 (fun u => QPhase.mkFrac (c * (((u ⟨0, by omega⟩).val : Int) ^ 3)) p hp.pos) := by
        intro c
        have hu3 : ∀ u : Nat, u ^ 3 = 6 * binom u 3 + 6 * binom u 2 + binom u 1 := by
          intro u; induction u with
          | zero => simp [binom]
          | succ n ihn =>
            have hb1 : binom n 1 = n := binom_one n
            have hb2 : 2 * binom n 2 = n * (n - 1) := by
              clear ihn hb1; induction n with
              | zero => simp [binom]
              | succ k ihk =>
                rw [binom, Nat.mul_add, ihk, binom_one]
                cases k with
                | zero => simp
                | succ r => simp only [Nat.add_sub_cancel] at ihk ⊢; grind
            have hb3_step : binom (n + 1) 3 = binom n 2 + binom n 3 := rfl
            have hb2_step : binom (n + 1) 2 = binom n 1 + binom n 2 := rfl
            have hb1_step : binom (n + 1) 1 = n + 1 := binom_one (n + 1)
            rw [hb3_step, hb2_step, hb1_step]
            have : (n + 1) ^ 3 = n ^ 3 + 3 * n * n + 3 * n + 1 := by simp [Nat.pow_succ]; grind
            have h6b2 : 6 * binom n 2 = 3 * (2 * binom n 2) := by omega
            rw [this, ihn]
            cases n with
            | zero => simp [binom]
            | succ r => simp only [Nat.add_sub_cancel] at hb2; grind
        let a1 : Vec p 1 := fun _ => ⟨1, by omega⟩
        let a2 : Vec p 1 := fun _ => ⟨2, by omega⟩
        let a3 : Vec p 1 := fun _ => ⟨3, by omega⟩
        have hL1 : InDiagClifford p 1 hp.pos 3 (binomPhase hp.pos a1 1) :=
          inDiagClifford_binomPhase hp 3 1 a1 (Nat.le_refl 1) (by unfold multiDeg; simp [sumNat, a1])
        have hL2 : InDiagClifford p 1 hp.pos 3 (binomPhase hp.pos a2 1) :=
          inDiagClifford_binomPhase hp 3 1 a2 (Nat.le_refl 1) (by unfold multiDeg; simp [sumNat, a2])
        have hL3 : InDiagClifford p 1 hp.pos 3 (binomPhase hp.pos a3 1) :=
          inDiagClifford_binomPhase hp 3 1 a3 (Nat.le_refl 1) (by unfold multiDeg; simp [sumNat, a3])
        have hcomb := inDiagClifford_add (inDiagClifford_add (inDiagClifford_zsmul (6 * c) hL3) (inDiagClifford_zsmul (6 * c) hL2)) (inDiagClifford_zsmul c hL1)
        refine inDiagClifford_congr ?_ hcomb
        intro u
        have hbp1 : binomProd u a1 = binom (u ⟨0, by omega⟩).val 1 := by unfold binomProd; simp [prodNat, a1]
        have hbp2 : binomProd u a2 = binom (u ⟨0, by omega⟩).val 2 := by unfold binomProd; simp [prodNat, a2]
        have hbp3 : binomProd u a3 = binom (u ⟨0, by omega⟩).val 3 := by unfold binomProd; simp [prodNat, a3]
        have hu3_i : (((u ⟨0, by omega⟩).val : Int) ^ 3) =
            6 * (binom (u ⟨0, by omega⟩).val 3 : Int) + 6 * (binom (u ⟨0, by omega⟩).val 2 : Int) + (binom (u ⟨0, by omega⟩).val 1 : Int) := by
          have h := congrArg (Nat.cast (R := Int)) (hu3 (u ⟨0, by omega⟩).val)
          simp only [Int.natCast_pow, Int.natCast_add, Int.natCast_mul] at h; exact h
        apply QPhase.eqMod1_of_eqQ; unfold binomPhase QPhase.zsmul QPhase.EqQ
        dsimp only; rw [hbp1, hbp2, hbp3]
        change (((((6 * c * (binom (u ⟨0, by omega⟩).val 3 : Int)) * ((p ^ 1 : Nat) : Int) +
                   (6 * c * (binom (u ⟨0, by omega⟩).val 2 : Int)) * ((p ^ 1 : Nat) : Int)) * ((p ^ 1 : Nat) : Int) +
                  (c * (binom (u ⟨0, by omega⟩).val 1 : Int)) * ((p ^ 1 * p ^ 1 : Nat) : Int)) * (p : Int))) =
               ((c * (((u ⟨0, by omega⟩).val : Int) ^ 3)) * (((p ^ 1 * p ^ 1) * p ^ 1 : Nat) : Int))
        simp only [Nat.pow_one, Int.natCast_mul]; grind
      let pm1 : Fin p := ⟨p - 1, by omega⟩
      let one : Fin p := ⟨1, by omega⟩
      let N : Fin 4 → Vec p 3 := fun b i =>
        if b.val = 0 then one
        else if b.val = 1 then if i.val = 0 then one else pm1
        else if b.val = 2 then if i.val = 2 then pm1 else one
        else if i.val = 1 then pm1 else one
      let f_std : Fin 3 → Vec p 1 → QPhase := fun _ _ => 0
      let f_anc : Fin 4 → Vec p 1 → QPhase := fun b u =>
        if b.val < 2 then QPhase.mkFrac ((inv24 : Int) * (((u ⟨0, by omega⟩).val : Int) ^ 3)) p hp.pos
        else QPhase.mkFrac ((-(inv24 : Int)) * (((u ⟨0, by omega⟩).val : Int) ^ 3)) p hp.pos
      refine ⟨N, f_std, f_anc, fun _ => inDiagClifford_zero_fun hp.pos, fun b => ?_, fun x => ?_⟩
      · dsimp only [f_anc]; by_cases hb : b.val < 2 <;> simp only [hb, ↓reduceIte]
        · exact hcubic_lvl _
        · exact hcubic_lvl _
      · rw [finRange_three, finRange_four]; simp only [QPhase.sumList]
        have hsum04 : ∀ B0 B1 B2 B3 : Int,
            QPhase.EqMod1
              ((0 + (0 + (0 + 0))) +
               (QPhase.mkFrac B0 p hp.pos + (QPhase.mkFrac B1 p hp.pos + (QPhase.mkFrac B2 p hp.pos + (QPhase.mkFrac B3 p hp.pos + 0)))))
              (QPhase.mkFrac (B0 + B1 + B2 + B3) p hp.pos) := by
          intro B0 B1 B2 B3
          have hz : QPhase.EqMod1 (0 : QPhase) (QPhase.mkFrac 0 p hp.pos) :=
            QPhase.eqMod1_of_eqQ (by unfold QPhase.EqQ; change (0 : Int) * (p : Int) = 0 * 1; simp)
          have h00 : QPhase.EqMod1 (0 + (0 + (0 + 0))) (QPhase.mkFrac 0 p hp.pos) :=
            QPhase.eqMod1_of_eqQ (by unfold QPhase.EqQ; change (0 : Int) * (p : Int) = 0 * 1; simp)
          have h3 := QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (QPhase.eqMod1_refl (QPhase.mkFrac B3 p hp.pos)) hz) (mkFrac_add_eqMod1 B3 0 p hp.pos)
          have h2 := QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (QPhase.eqMod1_refl (QPhase.mkFrac B2 p hp.pos)) h3) (mkFrac_add_eqMod1 B2 (B3 + 0) p hp.pos)
          have h1 := QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (QPhase.eqMod1_refl (QPhase.mkFrac B1 p hp.pos)) h2) (mkFrac_add_eqMod1 B1 (B2 + (B3 + 0)) p hp.pos)
          have h0 := QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (QPhase.eqMod1_refl (QPhase.mkFrac B0 p hp.pos)) h1) (mkFrac_add_eqMod1 B0 (B1 + (B2 + (B3 + 0))) p hp.pos)
          refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr h00 h0) (QPhase.eqMod1_trans (mkFrac_add_eqMod1 0 (B0 + (B1 + (B2 + (B3 + 0)))) p hp.pos) ?_)
          apply QPhase.eqMod1_of_eqQ; unfold QPhase.EqQ; grind
        dsimp only [f_std, f_anc]
        refine QPhase.eqMod1_trans ?_ (QPhase.eqMod1_symm (hsum04 _ _ _ _))
        let X : Nat := (x ⟨0, by omega⟩).val
        let Y : Nat := (x ⟨1, by omega⟩).val
        let Z : Nat := (x ⟨2, by omega⟩).val
        have hL0 : (vecDot hp.pos (N ⟨0, by omega⟩) x).val = (X + Y + Z) % p := by
          dsimp only [vecDot, N, one]; simp [sumNat, X, Y, Z, Nat.add_assoc]
        have hL1 : (vecDot hp.pos (N ⟨1, by omega⟩) x).val = (X + (p - 1) * Y + (p - 1) * Z) % p := by
          dsimp only [vecDot, N, one, pm1]; simp [sumNat, X, Y, Z, Nat.add_assoc]
        have hL2 : (vecDot hp.pos (N ⟨2, by omega⟩) x).val = (X + Y + (p - 1) * Z) % p := by
          dsimp only [vecDot, N, one, pm1]; simp [sumNat, X, Y, Z, Nat.add_assoc]
        have hL3 : (vecDot hp.pos (N ⟨3, by omega⟩) x).val = (X + (p - 1) * Y + Z) % p := by
          dsimp only [vecDot, N, one, pm1]; simp [sumNat, X, Y, Z, Nat.add_assoc]
        have hmod_cube : ∀ A : Nat, ∃ q : Int, (((A % p : Nat) : Int) ^ 3) - ((A : Int) ^ 3) = q * (p : Int) := by
          intro A
          have hdm := Nat.div_add_mod A p
          have hc : ((p * (A / p) + A % p : Nat) : Int) = (A : Int) := congrArg Nat.cast hdm
          simp only [Int.natCast_add, Int.natCast_mul] at hc
          let k : Int := ((A / p : Nat) : Int)
          let r : Int := ((A % p : Nat) : Int)
          refine ⟨-(k * (r * r + r * (A : Int) + (A : Int) * (A : Int))), ?_⟩
          dsimp only [k, r]; grind
        have h24_rel : ∃ q24 : Int, (24 : Int) * (inv24 : Int) - 1 = q24 * (p : Int) := by
          have hdm := Nat.div_add_mod (24 * inv24) p; rw [h24_inv] at hdm
          have hc : ((p * ((24 * inv24) / p) + 1 : Nat) : Int) = ((24 * inv24 : Nat) : Int) := congrArg Nat.cast hdm
          simp only [Int.natCast_add, Int.natCast_mul] at hc
          exact ⟨((24 * inv24) / p : Nat), by grind⟩
        obtain ⟨q24, hq24⟩ := h24_rel
        obtain ⟨c0, hc0⟩ := hmod_cube (X + Y + Z)
        obtain ⟨c1, hc1⟩ := hmod_cube (X + (p - 1) * Y + (p - 1) * Z)
        obtain ⟨c2, hc2⟩ := hmod_cube (X + Y + (p - 1) * Z)
        obtain ⟨c3, hc3⟩ := hmod_cube (X + (p - 1) * Y + Z)
        have hpm1_cast : ((p - 1 : Nat) : Int) = (p : Int) - 1 := by omega
        simp only [Int.natCast_add, Int.natCast_mul, hpm1_cast] at hc0 hc1 hc2 hc3
        obtain ⟨K, hK⟩ := pol4_alg_aux (p : Int) (X : Int) (Y : Int) (Z : Int)
          (((X + Y + Z) % p : Nat) : Int)
          (((X + (p - 1) * Y + (p - 1) * Z) % p : Nat) : Int)
          (((X + Y + (p - 1) * Z) % p : Nat) : Int)
          (((X + (p - 1) * Y + Z) % p : Nat) : Int)
          (inv24 : Int) q24 c0 c1 c2 c3 hq24 hc0 hc1 hc2 hc3
        refine ⟨K, ?_⟩
        unfold cczPhase; dsimp only [QPhase.mkFrac]
        rw [hL0, hL1, hL2, hL3]
        change (((X * Y * Z : Nat) : Int) * (p : Int)) -
               (((inv24 : Int) * (((((X + Y + Z) % p : Nat) : Int)) ^ 3) +
                 (inv24 : Int) * (((((X + (p - 1) * Y + (p - 1) * Z) % p : Nat) : Int)) ^ 3) +
                 (-(inv24 : Int)) * (((((X + Y + (p - 1) * Z) % p : Nat) : Int)) ^ 3) +
                 (-(inv24 : Int)) * (((((X + (p - 1) * Y + Z) % p : Nat) : Int)) ^ 3)) * (p : Int)) =
               K * ((p : Int) * (p : Int))
        simp only [Int.natCast_mul]
        rw [← Int.sub_mul, hK, Int.mul_assoc]

/--
**Theorem 3f (Universal 2-Ancilla Lower Bound `r_{ab}(CCZ_p) ≥ 3` for ALL primes `p`, with arbitrary affine shifts)**:
For **every prime `p`** (including ALL `p ≡ 1 (mod 3)`!), NO 2-ancilla level-3 abelian decomposition
of `CCZ_p` exists, even with arbitrary global phase `c0` and arbitrary affine shifts `N_b · x + d_b`.
Combined with Theorem 3c (`ccz_mod3_dft_collapse`), this proves the **exact equality `r_{ab}(CCZ_p) = 3`**
for every prime `p ≡ 1 (mod 3)`.
-/
theorem ccz_two_ancilla_impossible {p : Nat} (hp : IsPrime p)
    (c0 : QPhase) (N : Fin 2 → Vec p 3) (d : Fin 2 → Fin p)
    (f_std : Fin 3 → Vec p 1 → QPhase) (f_anc : Fin 2 → Vec p 1 → QPhase)
    (hf_std : ∀ i : Fin 3, InDiagClifford p 1 hp.pos 3 (f_std i))
    (hf_anc : ∀ b : Fin 2, InDiagClifford p 1 hp.pos 3 (f_anc b))
    (hdecomp : ∀ x : Vec p 3,
      QPhase.EqMod1 (cczPhase hp.pos x)
        (c0 + QPhase.sumList (List.finRange 3) (fun i => f_std i (fun _ => x i)) +
              QPhase.sumList (List.finRange 2) (fun b => f_anc b (fun _ =>
                ⟨((vecDot hp.pos (N b) x).val + (d b).val) % p, Nat.mod_lt _ hp.pos⟩)))) :
    False := by
  let N' : Fin 3 → Vec p 3 := fun b => if h : b.val < 2 then N ⟨b.val, h⟩ else vecZero p 3 hp.pos
  let g_anc' : Fin 3 → Vec p 1 → QPhase := fun b u =>
    if h : b.val < 2 then f_anc ⟨b.val, h⟩ (vecAdd hp.pos u (fun _ => d ⟨b.val, h⟩)) else 0
  have hg_anc' : ∀ b : Fin 3, InDiagClifford p 1 hp.pos 3 (g_anc' b) := by
    intro b; dsimp only [g_anc']
    by_cases h : b.val < 2
    · simp only [h, ↓reduceDIte]; exact inDiagClifford_translate (fun _ => d ⟨b.val, h⟩) (hf_anc ⟨b.val, h⟩)
    · simp only [h, ↓reduceDIte]; exact inDiagClifford_zero_fun hp.pos
  have hdecomp' : ∀ x : Vec p 3,
      QPhase.EqMod1 (cczPhase hp.pos x)
        (c0 + QPhase.sumList (List.finRange 3) (fun i => f_std i (fun _ => x i)) +
              QPhase.sumList (List.finRange 3) (fun b => g_anc' b (fun _ => vecDot hp.pos (N' b) x))) := by
    intro x
    refine QPhase.eqMod1_trans (hdecomp x) ?_
    refine QPhase.eqMod1_add_congr (QPhase.eqMod1_refl _) ?_
    rw [finRange_two, finRange_three]; simp only [QPhase.sumList, g_anc', N']
    refine QPhase.eqMod1_add_congr (QPhase.eqMod1_refl _) ?_
    refine QPhase.eqMod1_add_congr (QPhase.eqMod1_refl _) ?_
    exact QPhase.eqMod1_symm (QPhase.eqMod1_add_zero 0)
  obtain ⟨lam, h111, h210, h120, h201, h102, h021, h012⟩ :=
    ccz_3anc_extract_seven_eqs hp c0 N' f_std g_anc' hf_std hg_anc' hdecomp'
  have hnz2 := seven_eq_all_nonzero hp lam (fun m => (N' m 0).val) (fun m => (N' m 1).val) (fun m => (N' m 2).val)
    h111 h210 h120 h201 h102 h021 h012 ⟨2, by omega⟩
  have hzero2 : (N' ⟨2, by omega⟩ 0).val = 0 := rfl
  exact hnz2 ⟨0, by rw [hzero2]; simp⟩

/--
**Theorem 3g (Affine-Shift Mod-3 Obstruction)**:
Extends Theorem 3d (`ccz_mod3_obstruction`) to **arbitrary affine ancilla shifts** `N_b · x + d_b`
for `p = 3` and every prime `p ≡ 2 (mod 3)`, by absorbing `d_b` into translated level-3 single-qudit gates
via `inDiagClifford_translate`.
-/
theorem ccz_mod3_obstruction_affine {p : Nat} (hp : IsPrime p) (hmod : p = 3 ∨ p % 3 = 2)
    (c0 : QPhase) (N : Fin 3 → Vec p 3) (d : Fin 3 → Fin p)
    (f_std f_anc : Fin 3 → Vec p 1 → QPhase)
    (hf_std : ∀ i : Fin 3, InDiagClifford p 1 hp.pos 3 (f_std i))
    (hf_anc : ∀ b : Fin 3, InDiagClifford p 1 hp.pos 3 (f_anc b))
    (hdecomp : ∀ x : Vec p 3,
      QPhase.EqMod1 (cczPhase hp.pos x)
        (c0 + QPhase.sumList (List.finRange 3) (fun i => f_std i (fun _ => x i)) +
              QPhase.sumList (List.finRange 3) (fun b => f_anc b (fun _ =>
                ⟨((vecDot hp.pos (N b) x).val + (d b).val) % p, Nat.mod_lt _ hp.pos⟩)))) :
    False := by
  let g_anc : Fin 3 → Vec p 1 → QPhase := fun b u => f_anc b (vecAdd hp.pos u (fun _ => d b))
  have hg_anc : ∀ b : Fin 3, InDiagClifford p 1 hp.pos 3 (g_anc b) :=
    fun b => inDiagClifford_translate (fun _ => d b) (hf_anc b)
  exact ccz_mod3_obstruction hp hmod c0 N f_std g_anc hf_std hg_anc hdecomp

end CliffordRadon
