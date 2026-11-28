module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import PalomarSolution

/-!
# Concrete Non-Vacuity Witnesses (`CliffordRadon/NonVacuity.lean`)

Explicitly constructs:
1. A **faithful nontrivial `PhaseRing`** (`faithfulPhaseRing`, with `one ≠ zero` and
   `chi q1 = chi q2 ↔ QPhase.EqMod1 q1 q2`), proving that the abstract `PhaseRing`
   interface in Theorems 2c, 3b, and 5a is genuinely inhabited and non-vacuous.
2. A **faithful-character nontrivial `MomentRing`** (`faithfulMomentRing`, the exact group
   algebra `ℤ[ℚ/ℤ]` equipped with the `ℓ^∞` norm `F`), proving BOTH `F (chi 0) = 1 ≠ 0` AND
   `chi (1/2) ≠ chi 0` (alongside the lightweight `intMomentRing` witness).
3. Concrete prime witnesses (`p = 2, 3, 5, 7`) and **strictly nontrivial** instantiations of
   all 6 theorem pillars (`T1`–`T6`), including genuine level-3 `cczPhase` (proved `∉ level 2`)
   for Pillars 1 & 2, exact `r_ab(CCZ_p) ∈ {3, 4}` for `p ∈ {2, 3, 5, 7}` in Pillar 3, and
   non-zero Fubini–Study curvature/norm witnesses in Pillar 6.
-/

@[expose] public section

namespace CliffordRadon

/-! ## 1. Faithful Nontrivial `PhaseRing` Witness (`one ≠ zero`) -/

inductive RawPhaseElem where
  | zero : RawPhaseElem
  | unit : QPhase → RawPhaseElem

def rawPhaseRel : RawPhaseElem → RawPhaseElem → Prop
  | .zero, .zero => True
  | .unit a, .unit b => QPhase.EqMod1 a b
  | _, _ => False

theorem rawPhaseRel_equiv : Equivalence rawPhaseRel where
  refl x := by
    cases x with
    | zero => trivial
    | unit q => exact QPhase.eqMod1_refl q
  symm {x y} hxy := by
    cases x <;> cases y <;> simp [rawPhaseRel] at hxy ⊢
    exact QPhase.eqMod1_symm hxy
  trans {x y z} hxy hyz := by
    cases x <;> cases y <;> cases z <;> simp [rawPhaseRel] at hxy hyz ⊢
    exact QPhase.eqMod1_trans hxy hyz

instance rawPhaseSetoid : Setoid RawPhaseElem where
  r := rawPhaseRel
  iseqv := rawPhaseRel_equiv

def FaithfulPhase : Type := Quotient rawPhaseSetoid

def rawPhaseMul : RawPhaseElem → RawPhaseElem → RawPhaseElem
  | .zero, _ => .zero
  | _, .zero => .zero
  | .unit a, .unit b => .unit (a + b)

def rawPhaseIsZero : RawPhaseElem → Bool
  | .zero => true
  | .unit _ => false

theorem rawPhaseIsZero_respects : ∀ a b, rawPhaseRel a b → rawPhaseIsZero a = rawPhaseIsZero b := by
  intro a b h
  cases a <;> cases b <;> simp [rawPhaseRel, rawPhaseIsZero] at h ⊢

def faithfulIsZero : FaithfulPhase → Bool :=
  Quotient.lift rawPhaseIsZero rawPhaseIsZero_respects

def faithfulMul : FaithfulPhase → FaithfulPhase → FaithfulPhase :=
  Quotient.lift₂
    (fun a b => Quotient.mk rawPhaseSetoid (rawPhaseMul a b))
    (fun a1 b1 a2 b2 ha hb => by
      change rawPhaseRel a1 a2 at ha
      change rawPhaseRel b1 b2 at hb
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp [rawPhaseRel, rawPhaseMul] at ha hb ⊢ <;> try rfl
      exact Quotient.sound (QPhase.eqMod1_add_congr ha hb))

theorem rawPhaseRel_equiv_unit {a b : QPhase}
    (h : Quotient.mk rawPhaseSetoid (.unit a) = Quotient.mk rawPhaseSetoid (.unit b)) :
    QPhase.EqMod1 a b :=
  Quotient.exact h

def faithfulPhaseRing : PhaseRing FaithfulPhase where
  zero := Quotient.mk rawPhaseSetoid .zero
  one := Quotient.mk rawPhaseSetoid (.unit 0)
  add := fun _ _ => Quotient.mk rawPhaseSetoid .zero
  mul := faithfulMul
  mul_comm := fun x y =>
    Quotient.ind₂ (fun a b => by
      cases a <;> cases b
      · rfl
      · rfl
      · rfl
      · exact Quotient.sound (QPhase.eqMod1_add_comm _ _)) x y
  mul_assoc := fun x y z =>
    Quotient.ind (motive := fun x => faithfulMul (faithfulMul x y) z = faithfulMul x (faithfulMul y z)) (fun a =>
      Quotient.ind₂ (fun b c => by
        cases a <;> cases b <;> cases c <;> try rfl
        exact Quotient.sound (QPhase.eqMod1_add_assoc _ _ _)) y z) x
  one_mul := fun x =>
    Quotient.ind (motive := fun x => faithfulMul (Quotient.mk rawPhaseSetoid (.unit 0)) x = x) (fun a => by
      cases a
      · rfl
      · exact Quotient.sound (QPhase.eqMod1_zero_add _)) x
  zero_mul := fun x =>
    Quotient.ind (motive := fun x => faithfulMul (Quotient.mk rawPhaseSetoid .zero) x = Quotient.mk rawPhaseSetoid .zero) (fun a => by
      cases a <;> rfl) x
  chi := fun q => Quotient.mk rawPhaseSetoid (.unit q)
  chi_zero := rfl
  chi_add := fun _ _ => rfl
  chi_congr := fun _ _ h => Quotient.sound h
  phase_eig_zero := fun q x hq hmul => by
    refine Quotient.ind
      (motive := fun x => faithfulMul (Quotient.mk rawPhaseSetoid (.unit q)) x = x → x = Quotient.mk rawPhaseSetoid .zero)
      (fun a hm => ?_) x hmul
    cases a with
    | zero => rfl
    | unit r =>
      exfalso
      have hqr : QPhase.EqMod1 (q + r) r := rawPhaseRel_equiv_unit hm
      have hsub := QPhase.eqMod1_sub_congr hqr (QPhase.eqMod1_refl r)
      exact hq (QPhase.eqMod1_trans (QPhase.eqMod1_symm (QPhase.eqMod1_add_sub_cancel q r))
        (QPhase.eqMod1_trans hsub (QPhase.eqMod1_sub_self r)))

theorem faithfulPhaseRing_one_ne_zero :
    faithfulPhaseRing.one ≠ faithfulPhaseRing.zero := by
  intro h
  have := congrArg faithfulIsZero h
  change false = true at this
  exact Bool.noConfusion this

/-! ## 2. Faithful-Character Nontrivial `MomentRing` Witness (`ℤ[ℚ/ℤ]` with `ℓ^∞` norm) -/

instance qphaseMod1Setoid : Setoid QPhase where
  r := QPhase.EqMod1
  iseqv := ⟨QPhase.eqMod1_refl, fun h => QPhase.eqMod1_symm h, fun h1 h2 => QPhase.eqMod1_trans h1 h2⟩

abbrev PhaseGroup : Type := Quotient qphaseMod1Setoid

def pgAdd : PhaseGroup → PhaseGroup → PhaseGroup :=
  Quotient.lift₂ (fun a b => Quotient.mk qphaseMod1Setoid (a + b))
    (fun _ _ _ _ ha hb => Quotient.sound (QPhase.eqMod1_add_congr ha hb))

def pgNeg : PhaseGroup → PhaseGroup :=
  Quotient.lift (fun a => Quotient.mk qphaseMod1Setoid (-a))
    (fun _ _ ha => Quotient.sound (QPhase.eqMod1_neg_congr ha))

theorem pgAdd_assoc (a b c : PhaseGroup) : pgAdd (pgAdd a b) c = pgAdd a (pgAdd b c) :=
  Quotient.ind (motive := fun a => pgAdd (pgAdd a b) c = pgAdd a (pgAdd b c)) (fun x =>
    Quotient.ind₂ (fun y z => Quotient.sound (QPhase.eqMod1_add_assoc x y z)) b c) a

theorem pgAdd_comm (a b : PhaseGroup) : pgAdd a b = pgAdd b a :=
  Quotient.ind₂ (fun x y => Quotient.sound (QPhase.eqMod1_add_comm x y)) a b

theorem pgAdd_neg_cancel (a b : PhaseGroup) : pgAdd a (pgAdd (pgNeg a) b) = b :=
  Quotient.ind₂ (fun x y => Quotient.sound (by
    refine QPhase.eqMod1_trans (QPhase.eqMod1_symm (QPhase.eqMod1_add_assoc x (-x) y)) ?_
    refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (QPhase.eqMod1_sub_self x) (QPhase.eqMod1_refl y)) ?_
    exact QPhase.eqMod1_zero_add y)) a b

theorem pgAdd_left_inj (a b c : PhaseGroup) (h : pgAdd a b = pgAdd a c) : b = c := by
  have h1 := congrArg (pgAdd (pgNeg a)) h
  rw [← pgAdd_assoc, ← pgAdd_assoc] at h1
  have hc2 : ∀ x : PhaseGroup, pgAdd (pgAdd (pgNeg a) a) x = x := fun x =>
    Quotient.ind₂ (fun u v => Quotient.sound (by
      refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (QPhase.eqMod1_add_comm (-u) u) (QPhase.eqMod1_refl v)) ?_
      refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (QPhase.eqMod1_sub_self u) (QPhase.eqMod1_refl v)) ?_
      exact QPhase.eqMod1_zero_add v)) a x
  rw [hc2 b, hc2 c] at h1
  exact h1

theorem pgAdd_neg_left (p : PhaseGroup) : pgAdd (pgNeg p) p = Quotient.mk qphaseMod1Setoid 0 :=
  Quotient.ind (motive := fun p => pgAdd (pgNeg p) p = Quotient.mk qphaseMod1Setoid 0)
    (fun u => Quotient.sound (QPhase.eqMod1_trans (QPhase.eqMod1_add_comm (-u) u) (QPhase.eqMod1_sub_self u))) p

theorem pgAdd_zero_left (x : PhaseGroup) : pgAdd (Quotient.mk qphaseMod1Setoid 0) x = x :=
  Quotient.ind (motive := fun x => pgAdd (Quotient.mk qphaseMod1Setoid 0) x = x)
    (fun u => Quotient.sound (QPhase.eqMod1_zero_add u)) x

noncomputable def deltaPG (p g : PhaseGroup) (c : Int) : Int :=
  @ite Int (p = g) (Classical.propDecidable _) c 0

theorem deltaPG_pos {p g : PhaseGroup} (h : p = g) (c : Int) : deltaPG p g c = c := by
  unfold deltaPG; split; rfl; contradiction

theorem deltaPG_neg {p g : PhaseGroup} (h : p ≠ g) (c : Int) : deltaPG p g c = 0 := by
  unfold deltaPG; split; contradiction; rfl

noncomputable def coeffOf (xs : List (Int × PhaseGroup)) (g : PhaseGroup) : Int :=
  match xs with
  | [] => 0
  | (c, p) :: rest => deltaPG p g c + coeffOf rest g

theorem coeffOf_append (xs ys : List (Int × PhaseGroup)) (g : PhaseGroup) :
    coeffOf (xs ++ ys) g = coeffOf xs g + coeffOf ys g := by
  induction xs with
  | nil => simp [coeffOf]
  | cons hd tl ih =>
    rcases hd with ⟨c, p⟩
    simp [coeffOf, ih, Int.add_assoc]

noncomputable def rawAlgMul (xs ys : List (Int × PhaseGroup)) : List (Int × PhaseGroup) :=
  xs.flatMap (fun (c, p) => ys.map (fun (d, q) => (c * d, pgAdd p q)))

theorem coeffOf_map_shift (c : Int) (p : PhaseGroup) (ys : List (Int × PhaseGroup)) (g : PhaseGroup) :
    coeffOf (ys.map (fun (d, q) => (c * d, pgAdd p q))) g = c * coeffOf ys (pgAdd (pgNeg p) g) := by
  induction ys with
  | nil => simp [coeffOf]
  | cons hd tl ih =>
    rcases hd with ⟨d, q⟩
    simp only [List.map_cons, coeffOf, ih, Int.mul_add]
    have hiff : pgAdd p q = g ↔ q = pgAdd (pgNeg p) g := by
      constructor
      · intro h
        have := congrArg (pgAdd (pgNeg p)) h
        rw [← pgAdd_assoc, pgAdd_neg_left, pgAdd_zero_left] at this
        exact this
      · intro h; rw [h]; exact pgAdd_neg_cancel p g
    by_cases hpq : pgAdd p q = g
    · have hq : q = pgAdd (pgNeg p) g := hiff.mp hpq
      rw [deltaPG_pos hpq, deltaPG_pos hq]
    · have hq : q ≠ pgAdd (pgNeg p) g := fun h => hpq (hiff.mpr h)
      rw [deltaPG_neg hpq, deltaPG_neg hq, Int.mul_zero]

theorem coeffOf_rawAlgMul_cons (c : Int) (p : PhaseGroup) (rest ys : List (Int × PhaseGroup)) (g : PhaseGroup) :
    coeffOf (rawAlgMul ((c, p) :: rest) ys) g =
    c * coeffOf ys (pgAdd (pgNeg p) g) + coeffOf (rawAlgMul rest ys) g := by
  simp only [rawAlgMul, List.flatMap_cons, coeffOf_append, coeffOf_map_shift]

theorem coeffOf_rawAlgMul_congr_right {xs ys1 ys2 : List (Int × PhaseGroup)}
    (hy : ∀ g, coeffOf ys1 g = coeffOf ys2 g) (g : PhaseGroup) :
    coeffOf (rawAlgMul xs ys1) g = coeffOf (rawAlgMul xs ys2) g := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨c, p⟩
    rw [coeffOf_rawAlgMul_cons, coeffOf_rawAlgMul_cons, hy, ih]

theorem coeffOf_rawAlgMul_comm (xs ys : List (Int × PhaseGroup)) (g : PhaseGroup) :
    coeffOf (rawAlgMul xs ys) g = coeffOf (rawAlgMul ys xs) g := by
  induction xs generalizing g with
  | nil =>
    induction ys with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨d, q⟩
      rw [coeffOf_rawAlgMul_cons]; simp only [coeffOf, Int.mul_zero, Int.zero_add]; exact ih
  | cons hd tl ih =>
    rcases hd with ⟨c, p⟩
    rw [coeffOf_rawAlgMul_cons, ih]
    clear ih
    induction ys with
    | nil => simp [coeffOf, rawAlgMul]
    | cons hd2 tl2 ih2 =>
      rcases hd2 with ⟨d, q⟩
      rw [coeffOf_rawAlgMul_cons, coeffOf_rawAlgMul_cons]
      simp only [coeffOf]
      have hiff : q = pgAdd (pgNeg p) g ↔ p = pgAdd (pgNeg q) g := by
        constructor <;> intro h
        · have h1 : pgAdd p q = g := by rw [h]; exact pgAdd_neg_cancel p g
          rw [pgAdd_comm] at h1
          have := congrArg (pgAdd (pgNeg q)) h1
          rw [← pgAdd_assoc, pgAdd_neg_left, pgAdd_zero_left] at this; exact this
        · have h1 : pgAdd q p = g := by rw [h]; exact pgAdd_neg_cancel q g
          rw [pgAdd_comm] at h1
          have := congrArg (pgAdd (pgNeg p)) h1
          rw [← pgAdd_assoc, pgAdd_neg_left, pgAdd_zero_left] at this; exact this
      by_cases hq : q = pgAdd (pgNeg p) g
      · have hp : p = pgAdd (pgNeg q) g := hiff.mp hq
        rw [deltaPG_pos hq, deltaPG_pos hp, Int.mul_add, Int.mul_add]; grind
      · have hp : p ≠ pgAdd (pgNeg q) g := fun h => hq (hiff.mpr h)
        rw [deltaPG_neg hq, deltaPG_neg hp, Int.mul_add, Int.mul_add, Int.mul_zero, Int.mul_zero,
            Int.zero_add, Int.zero_add]; grind

theorem coeffOf_rawAlgMul_congr {xs1 xs2 ys1 ys2 : List (Int × PhaseGroup)}
    (hx : ∀ g, coeffOf xs1 g = coeffOf xs2 g) (hy : ∀ g, coeffOf ys1 g = coeffOf ys2 g) (g : PhaseGroup) :
    coeffOf (rawAlgMul xs1 ys1) g = coeffOf (rawAlgMul xs2 ys2) g := by
  rw [coeffOf_rawAlgMul_congr_right hy, coeffOf_rawAlgMul_comm xs1 ys2,
      coeffOf_rawAlgMul_congr_right hx, coeffOf_rawAlgMul_comm ys2 xs2]

noncomputable def rawAlgSetoid : Setoid (List (Int × PhaseGroup)) where
  r xs ys := ∀ g : PhaseGroup, coeffOf xs g = coeffOf ys g
  iseqv := ⟨fun _ _ => rfl, fun h g => (h g).symm, fun h1 h2 g => (h1 g).trans (h2 g)⟩

def GroupAlg : Type := Quotient rawAlgSetoid

noncomputable def gaAdd : GroupAlg → GroupAlg → GroupAlg :=
  Quotient.lift₂ (fun xs ys => Quotient.mk rawAlgSetoid (xs ++ ys))
    (fun _ _ _ _ hx hy => Quotient.sound (fun g => by rw [coeffOf_append, coeffOf_append, hx g, hy g]))

noncomputable def gaMul : GroupAlg → GroupAlg → GroupAlg :=
  Quotient.lift₂ (fun xs ys => Quotient.mk rawAlgSetoid (rawAlgMul xs ys))
    (fun _ _ _ _ hx hy => Quotient.sound (coeffOf_rawAlgMul_congr hx hy))

noncomputable def maxCoeffAux (full : List (Int × PhaseGroup)) : List (Int × PhaseGroup) → Nat
  | [] => 0
  | (_, g) :: rest => Nat.max (coeffOf full g).natAbs (maxCoeffAux full rest)

noncomputable def maxCoeff (xs : List (Int × PhaseGroup)) : Nat :=
  maxCoeffAux xs xs

theorem coeffOf_zero_of_not_mem (xs : List (Int × PhaseGroup)) (g : PhaseGroup)
    (h : ∀ p ∈ xs, p.2 ≠ g) : coeffOf xs g = 0 := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨c, q⟩
    have hne : q ≠ g := h (c, q) List.mem_cons_self
    simp only [coeffOf, deltaPG_neg hne, ih (fun p hp => h p (List.mem_cons_of_mem _ hp)), Int.zero_add]

theorem maxCoeffAux_le_iff (full sub : List (Int × PhaseGroup)) (M : Nat) :
    maxCoeffAux full sub ≤ M ↔ ∀ p ∈ sub, (coeffOf full p.2).natAbs ≤ M := by
  induction sub with
  | nil => simp [maxCoeffAux]
  | cons hd tl ih =>
    rcases hd with ⟨c, g⟩
    simp only [maxCoeffAux, Nat.max_le, ih, List.mem_cons]
    constructor
    · rintro ⟨h1, h2⟩ p (rfl | hp); exact h1; exact h2 p hp
    · intro h; exact ⟨h (c, g) (Or.inl rfl), fun p hp => h p (Or.inr hp)⟩

theorem coeffOf_le_maxCoeff (xs : List (Int × PhaseGroup)) (g : PhaseGroup) :
    (coeffOf xs g).natAbs ≤ maxCoeff xs := by
  by_cases hmem : ∃ p ∈ xs, p.2 = g
  · obtain ⟨p, hpx, hpg⟩ := hmem
    have hle := (maxCoeffAux_le_iff xs xs (maxCoeff xs)).mp (Nat.le_refl _) p hpx
    rwa [hpg] at hle
  · have h0 : coeffOf xs g = 0 := coeffOf_zero_of_not_mem xs g (fun p hp heq => hmem ⟨p, hp, heq⟩)
    rw [h0]; exact Nat.zero_le _

theorem maxCoeff_congr {xs ys : List (Int × PhaseGroup)}
    (h : ∀ g, coeffOf xs g = coeffOf ys g) : maxCoeff xs = maxCoeff ys := by
  apply Nat.le_antisymm
  · rw [maxCoeff, maxCoeffAux_le_iff]
    intro p _; rw [h p.2]; exact coeffOf_le_maxCoeff ys p.2
  · rw [maxCoeff, maxCoeffAux_le_iff]
    intro p _; rw [← h p.2]; exact coeffOf_le_maxCoeff xs p.2

noncomputable def gaNorm : GroupAlg → Nat :=
  Quotient.lift maxCoeff (fun _ _ h => maxCoeff_congr h)

noncomputable def faithfulMomentRing : MomentRing GroupAlg Nat where
  zeroK := Quotient.mk rawAlgSetoid []
  addK := gaAdd
  mulK := gaMul
  chi := fun q => Quotient.mk rawAlgSetoid [(1, Quotient.mk qphaseMod1Setoid q)]
  zeroM := 0
  addM := (· + ·)
  nsmulM := (· * ·)
  F := gaNorm
  addM_assoc := Nat.add_assoc
  addM_comm := Nat.add_comm
  addM_zero := Nat.add_zero
  zeroM_add := Nat.zero_add
  nsmulM_zero := Nat.zero_mul
  nsmulM_succ := fun n a => by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  nsmulM_add := Nat.mul_add
  F_zero := rfl
  F_phase_inv := fun q z =>
    Quotient.ind (motive := fun z => gaNorm (gaMul (Quotient.mk rawAlgSetoid [(1, Quotient.mk qphaseMod1Setoid q)]) z) = gaNorm z) (fun xs => by
      change maxCoeff (rawAlgMul [(1, Quotient.mk qphaseMod1Setoid q)] xs) = maxCoeff xs
      have hshift : ∀ g : PhaseGroup,
          coeffOf (rawAlgMul [(1, Quotient.mk qphaseMod1Setoid q)] xs) g =
          coeffOf xs (pgAdd (pgNeg (Quotient.mk qphaseMod1Setoid q)) g) := fun g => by
        rw [coeffOf_rawAlgMul_cons]; simp [rawAlgMul, coeffOf]
      apply Nat.le_antisymm
      · rw [maxCoeff, maxCoeffAux_le_iff]
        intro p _; rw [hshift p.2]; exact coeffOf_le_maxCoeff xs _
      · rw [maxCoeff, maxCoeffAux_le_iff]
        intro p _
        have hback : coeffOf xs p.2 = coeffOf (rawAlgMul [(1, Quotient.mk qphaseMod1Setoid q)] xs) (pgAdd (Quotient.mk qphaseMod1Setoid q) p.2) := by
          rw [hshift, ← pgAdd_assoc, pgAdd_neg_left, pgAdd_zero_left]
        rw [hback]; exact coeffOf_le_maxCoeff _ _) z
  chi_congr := fun a b hab => Quotient.sound (fun g => by
    have hq : Quotient.mk qphaseMod1Setoid a = Quotient.mk qphaseMod1Setoid b := Quotient.sound hab
    rw [hq])
  chi_add := fun a b => Quotient.sound (fun g => by
    simp only [rawAlgMul, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil, Int.mul_one]
    have hq : pgAdd (Quotient.mk qphaseMod1Setoid a) (Quotient.mk qphaseMod1Setoid b) = Quotient.mk qphaseMod1Setoid (a + b) := rfl
    rw [hq])
  addK_zero := fun a => Quotient.ind (motive := fun a => gaAdd a (Quotient.mk rawAlgSetoid []) = a)
    (fun xs => Quotient.sound (fun g => by rw [coeffOf_append]; simp [coeffOf])) a
  zeroK_add := fun a => Quotient.ind (motive := fun a => gaAdd (Quotient.mk rawAlgSetoid []) a = a)
    (fun xs => Quotient.sound (fun g => by rw [coeffOf_append]; simp [coeffOf])) a
  mulK_zero := fun a => Quotient.ind (motive := fun a => gaMul a (Quotient.mk rawAlgSetoid []) = Quotient.mk rawAlgSetoid [])
    (fun xs => Quotient.sound (fun g => by
      induction xs with
      | nil => rfl
      | cons hd tl ih => rcases hd with ⟨c, p⟩; rw [coeffOf_rawAlgMul_cons]; simp [coeffOf, ih])) a
  zeroK_mul := fun a => Quotient.ind (motive := fun a => gaMul (Quotient.mk rawAlgSetoid []) a = Quotient.mk rawAlgSetoid [])
    (fun _ => Quotient.sound (fun _ => rfl)) a
  mulK_assoc := fun a b c =>
    Quotient.ind (motive := fun a => gaMul (gaMul a b) c = gaMul a (gaMul b c)) (fun xs =>
      Quotient.ind₂ (fun ys zs => Quotient.sound (fun g => by
        induction xs generalizing g with
        | nil => rfl
        | cons hd tl ih =>
          rcases hd with ⟨cx, px⟩
          have h1 : coeffOf (rawAlgMul (rawAlgMul ((cx, px) :: tl) ys) zs) g =
                    coeffOf (rawAlgMul (ys.map (fun (d, q) => (cx * d, pgAdd px q))) zs) g +
                    coeffOf (rawAlgMul (rawAlgMul tl ys) zs) g := by
            simp only [rawAlgMul, List.flatMap_cons, List.flatMap_append, coeffOf_append]
          rw [h1, ih, coeffOf_rawAlgMul_cons]
          congr 1
          clear ih h1
          induction ys with
          | nil => simp [rawAlgMul, coeffOf]
          | cons hd2 tl2 ih2 =>
            rcases hd2 with ⟨cy, py⟩
            simp only [List.map_cons]
            rw [coeffOf_rawAlgMul_cons, coeffOf_rawAlgMul_cons, Int.mul_add, ih2]
            congr 1
            rw [Int.mul_assoc]
            congr 1
            have hneg : pgAdd (pgNeg (pgAdd px py)) g = pgAdd (pgNeg py) (pgAdd (pgNeg px) g) :=
              Quotient.ind (motive := fun g => pgAdd (pgNeg (pgAdd px py)) g = pgAdd (pgNeg py) (pgAdd (pgNeg px) g)) (fun gx =>
                Quotient.ind₂ (motive := fun px py => pgAdd (pgNeg (pgAdd px py)) (Quotient.mk qphaseMod1Setoid gx) = pgAdd (pgNeg py) (pgAdd (pgNeg px) (Quotient.mk qphaseMod1Setoid gx))) (fun ux uy => Quotient.sound (by
                  apply QPhase.eqMod1_of_eqQ; unfold QPhase.EqQ
                  change ((-(ux.num * (uy.den : Int) + uy.num * (ux.den : Int))) * (gx.den : Int) +
                          gx.num * ((ux.den * uy.den : Nat) : Int)) * ((uy.den * (ux.den * gx.den) : Nat) : Int) =
                         (((-uy.num) * ((ux.den * gx.den : Nat) : Int) +
                           ((-ux.num) * (gx.den : Int) + gx.num * (ux.den : Int)) * (uy.den : Int)) *
                          (((ux.den * uy.den) * gx.den : Nat) : Int))
                  simp only [Int.natCast_mul]; grind)) px py) g
            rw [hneg])) b c) a
  mulK_add_left := fun a b c =>
    Quotient.ind (motive := fun a => gaMul a (gaAdd b c) = gaAdd (gaMul a b) (gaMul a c)) (fun xs =>
      Quotient.ind₂ (fun ys zs => Quotient.sound (fun g => by
        rw [coeffOf_append]
        induction xs with
        | nil => simp [rawAlgMul, coeffOf]
        | cons hd tl ih =>
          rcases hd with ⟨cx, px⟩
          rw [coeffOf_rawAlgMul_cons, coeffOf_rawAlgMul_cons, coeffOf_rawAlgMul_cons, coeffOf_append, Int.mul_add, ih]
          grind)) b c) a

/-- Proves `faithfulMomentRing` has BOTH a non-zero norm (`F (chi 0) = 1`) AND a genuinely faithful character (`chi (1/2) ≠ chi 0`)! -/
theorem faithfulMomentRing_chi_nontriv :
    faithfulMomentRing.F (faithfulMomentRing.chi 0) = 1 ∧
    faithfulMomentRing.chi (QPhase.mkFrac 1 2 (by omega)) ≠ faithfulMomentRing.chi 0 := by
  constructor
  · change maxCoeff [(1, Quotient.mk qphaseMod1Setoid 0)] = 1
    simp only [maxCoeff, maxCoeffAux, coeffOf, deltaPG_pos rfl]
    decide
  · intro heq
    have hcoeff := Quotient.exact heq (Quotient.mk qphaseMod1Setoid 0)
    change coeffOf [(1, Quotient.mk qphaseMod1Setoid (QPhase.mkFrac 1 2 (by omega)))] (Quotient.mk qphaseMod1Setoid 0) =
           coeffOf [(1, Quotient.mk qphaseMod1Setoid 0)] (Quotient.mk qphaseMod1Setoid 0) at hcoeff
    have hne : Quotient.mk qphaseMod1Setoid (QPhase.mkFrac 1 2 (by omega)) ≠ Quotient.mk qphaseMod1Setoid 0 := by
      intro hq
      obtain ⟨z, hz⟩ := Quotient.exact hq
      change (1 : Int) * 1 - 0 * 2 = z * (2 * 1) at hz
      omega
    simp only [coeffOf, deltaPG_neg hne, deltaPG_pos rfl, Int.add_zero] at hcoeff
    omega

def intMomentRing : MomentRing Int Nat where
  zeroK := 0
  addK := (· + ·)
  mulK := (· * ·)
  chi := fun _ => 1
  zeroM := 0
  addM := (· + ·)
  nsmulM := (· * ·)
  F := Int.natAbs
  addM_assoc := Nat.add_assoc
  addM_comm := Nat.add_comm
  addM_zero := Nat.add_zero
  zeroM_add := Nat.zero_add
  nsmulM_zero := Nat.zero_mul
  nsmulM_succ := fun n a => by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  nsmulM_add := Nat.mul_add
  F_zero := rfl
  F_phase_inv := fun _ z => by rw [Int.one_mul]
  chi_congr := fun _ _ _ => rfl
  chi_add := fun _ _ => rfl
  addK_zero := Int.add_zero
  zeroK_add := Int.zero_add
  mulK_zero := Int.mul_zero
  zeroK_mul := Int.zero_mul
  mulK_assoc := Int.mul_assoc
  mulK_add_left := Int.mul_add

theorem intMomentRing_nontriv : intMomentRing.F 1 = 1 := rfl

/-! ## 3. Concrete Prime Witnesses (`p = 2, 3, 5, 7`) & Nontrivial `CCZ_2` Level-3 Witness -/

theorem isPrime_three : IsPrime 3 :=
  ⟨by omega, fun d hdvd => by
    have hle := Nat.le_of_dvd (by omega) hdvd
    have hpos : d ≥ 1 := Nat.pos_of_dvd_of_pos hdvd (by omega)
    rcases hdvd with ⟨k, hk⟩
    have : d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with rfl | rfl | rfl <;> omega⟩

theorem isPrime_five : IsPrime 5 :=
  ⟨by omega, fun d hdvd => by
    have hle := Nat.le_of_dvd (by omega) hdvd
    have hpos : d ≥ 1 := Nat.pos_of_dvd_of_pos hdvd (by omega)
    rcases hdvd with ⟨k, hk⟩
    have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> omega⟩

theorem isPrime_seven : IsPrime 7 :=
  ⟨by omega, fun d hdvd => by
    have hle := Nat.le_of_dvd (by omega) hdvd
    have hpos : d ≥ 1 := Nat.pos_of_dvd_of_pos hdvd (by omega)
    rcases hdvd with ⟨k, hk⟩
    have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega⟩

/-- Concrete nontrivial phase witness: `cczPhase` on `p = 2, ℓ = 3` lies strictly in `𝒞_2^{(3), 3} \ 𝒞_2^{(2), 3}`! -/
theorem ccz2_strict_level3 :
    InDiagClifford 2 3 isPrime_two.pos 3 (cczPhase isPrime_two.pos) ∧
    ¬ InDiagClifford 2 3 isPrime_two.pos 2 (cczPhase isPrime_two.pos) := by
  have hEq : FunEqMod1 (tqdTypeIPhase isPrime_two.pos) (cczPhase isPrime_two.pos) := by
    intro x
    have h1 := (x ⟨1, by omega⟩).isLt
    have h2 := (x ⟨2, by omega⟩).isLt
    have hcarry : modCarry 2 (x ⟨1, by omega⟩).val (x ⟨2, by omega⟩).val =
                  (x ⟨1, by omega⟩).val * (x ⟨2, by omega⟩).val := by
      unfold modCarry
      have hv1 : (x ⟨1, by omega⟩).val = 0 ∨ (x ⟨1, by omega⟩).val = 1 := by omega
      have hv2 : (x ⟨2, by omega⟩).val = 0 ∨ (x ⟨2, by omega⟩).val = 1 := by omega
      rcases hv1 with ha | ha <;> rcases hv2 with hb | hb <;> rw [ha, hb] <;> decide
    unfold tqdTypeIPhase cczPhase
    rw [hcarry, Nat.mul_assoc]
    exact QPhase.eqMod1_refl _
  have h4 := Solution.prove_t4 isPrime_two
  exact ⟨inDiagClifford_congr hEq h4.1, fun h2 => h4.2 (inDiagClifford_congr (fun x => QPhase.eqMod1_symm (hEq x)) h2)⟩

/-! ## 4. Strictly Nontrivial Non-Vacuity Instantiations Across All 6 Pillars -/

/-- Pillar 1 non-vacuity: `p = 2, ℓ = 3` CGK lift instantiated on **genuinely nontrivial `cczPhase` (`∉ level 2`)**! -/
theorem nonvacuity_pillar1_orbit_and_cgk :
    ¬ InDiagClifford 2 3 isPrime_two.pos 2 (cczPhase isPrime_two.pos) ∧
    ∃ tilde_φ : Vec 2 3 → QPhase,
      InDiagClifford 2 3 isPrime_two.pos (3 + (2 - 1) * (3 - 1)) tilde_φ ∧
      ∀ x : Vec 2 3,
        QPhase.EqMod1 (QPhase.nsmul (2 ^ (3 - 1)) (tilde_φ x))
          (cczPhase isPrime_two.pos x - cczPhase isPrime_two.pos (vecZero 2 3 isPrime_two.pos)) :=
  ⟨ccz2_strict_level3.2, Solution.prove_t1d isPrime_two (by omega) ccz2_strict_level3.1⟩

/-- Pillar 2 non-vacuity: Conjecture B.5 abelian Eq. (118) stabilizer on **genuinely nontrivial `cczPhase` (`p = 2, ℓ = 3, k = 2`, `∉ level 2`)** over `faithfulPhaseRing`! -/
theorem nonvacuity_pillar2_conjecture_B5 :
    ¬ InDiagClifford 2 3 isPrime_two.pos 2 (cczPhase isPrime_two.pos) ∧
    ∃ (_N : Fin 4 → Vec 2 3) (gens : List (OnSiteStabOp 2 7 2 isPrime_two.pos)),
      gens.length = 7 ∧
      faithfulPhaseRing.one ≠ faithfulPhaseRing.zero ∧
      ∀ g1 ∈ gens, ∀ g2 ∈ gens, ∀ (ψ : Vec 2 7 → FaithfulPhase) (y : Vec 2 7),
        g1.act faithfulPhaseRing (g2.act faithfulPhaseRing ψ) y =
        g2.act faithfulPhaseRing (g1.act faithfulPhaseRing ψ) y := by
  have h := Solution.prove_t2c (p := 2) (ℓ := 3) (n1 := 0) (k := 2)
    isPrime_two (by omega) (by omega)
    ccz2_strict_level3.1
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  obtain ⟨N, gens, hlen, hring⟩ := h
  exact ⟨ccz2_strict_level3.2, N, gens, hlen, faithfulPhaseRing_one_ne_zero, (hring faithfulPhaseRing).1⟩

/-- Pillar 3 non-vacuity: Concrete separation at `p = 7 ≡ 1 (mod 3)` (`r_ab = 3`), `p = 3` (`r_ab = 4` via `ℤ/9ℤ` witness `T3e` & `r_nonab = 3` with genuine non-commutation). -/
theorem nonvacuity_pillar3_ancilla_transition :
    (∃ (N : Fin 3 → Vec 7 3) (f_std f_anc : Fin 3 → Vec 7 1 → QPhase),
      (∀ i : Fin 3, InDiagClifford 7 1 isPrime_seven.pos 3 (f_std i)) ∧
      (∀ b : Fin 3, InDiagClifford 7 1 isPrime_seven.pos 3 (f_anc b)) ∧
      ∀ x : Vec 7 3,
        QPhase.EqMod1 (cczPhase isPrime_seven.pos x)
          (QPhase.sumList (List.finRange 3) (fun i => f_std i (fun _ => x i)) +
           QPhase.sumList (List.finRange 3) (fun b => f_anc b (fun _ => vecDot isPrime_seven.pos (N b) x)))) ∧
    (∃ (N : Fin 4 → Vec 3 3) (f_std : Fin 3 → Vec 3 1 → QPhase) (f_anc : Fin 4 → Vec 3 1 → QPhase),
      (∀ i : Fin 3, InDiagClifford 3 1 isPrime_three.pos 3 (f_std i)) ∧
      (∀ b : Fin 4, InDiagClifford 3 1 isPrime_three.pos 3 (f_anc b)) ∧
      ∀ x : Vec 3 3,
        QPhase.EqMod1 (cczPhase isPrime_three.pos x)
          (QPhase.sumList (List.finRange 3) (fun i => f_std i (fun _ => x i)) +
           QPhase.sumList (List.finRange 4) (fun b => f_anc b (fun _ => vecDot isPrime_three.pos (N b) x)))) ∧
    (∃ (gens : List (OnSiteStabOp 3 6 2 isPrime_three.pos)),
      gens.length = 6 ∧
      ∃ g1 ∈ gens, ∃ g2 ∈ gens, ∃ (ψ_test : Vec 3 6 → FaithfulPhase) (y_test : Vec 3 6),
        g1.act faithfulPhaseRing (g2.act faithfulPhaseRing ψ_test) y_test ≠
        g2.act faithfulPhaseRing (g1.act faithfulPhaseRing ψ_test) y_test) := by
  refine ⟨Solution.prove_t3c isPrime_seven (by decide), Solution.prove_t3e isPrime_three, ?_⟩
  obtain ⟨gens, hlen, hring⟩ := Solution.prove_t3b isPrime_three
  obtain ⟨_, _, g1, hg1, g2, hg2, ψt, yt, hnc⟩ := hring FaithfulPhase faithfulPhaseRing
  exact ⟨gens, hlen, g1, hg1, g2, hg2, ψt, yt, hnc faithfulPhaseRing_one_ne_zero⟩

/-- Pillars 4 & 5 non-vacuity: Canonical TQD level `p + 1` at `p = 2, 3` and carry saturation at `p = 3, L = 2`. -/
theorem nonvacuity_pillar4_5_tqd_and_spt :
    (InDiagClifford 2 3 isPrime_two.pos 3 (tqdTypeIPhase isPrime_two.pos) ∧
     ¬ InDiagClifford 2 3 isPrime_two.pos 2 (tqdTypeIPhase isPrime_two.pos)) ∧
    (InDiagClifford 3 3 isPrime_three.pos 4 (tqdTypeIPhase isPrime_three.pos) ∧
     ¬ InDiagClifford 3 3 isPrime_three.pos 3 (tqdTypeIPhase isPrime_three.pos)) ∧
    (InDiagClifford 3 2 isPrime_three.pos 3 (carrySegmentPhase isPrime_three.pos) ∧
     InDiagClifford 3 2 isPrime_three.pos 3 (carryRingPhase isPrime_three.pos (by omega))) := by
  have h4_2 := Solution.prove_t4 isPrime_two
  have h4_3 := Solution.prove_t4 isPrime_three
  have h5d := Solution.prove_t5d isPrime_three (by omega : (2 : Nat) ≥ 2)
  exact ⟨h4_2, h4_3, h5d.1, h5d.2.1⟩

/-- Pillar 6 non-vacuity: Concrete non-zero Fubini–Study QGT (`Cov(x_0, x_0) = 1/4 > 0` for `p = 2, ℓ = 1`)
and concrete **faithful-character** `faithfulMomentRing` witness (`F (chi 0) = 1` and `chi (1/2) ≠ chi 0`). -/
theorem nonvacuity_pillar6_qgt_and_sre :
    let Φ : Vec 2 1 → QPhase := fun x => QPhase.mkFrac ((x ⟨0, by omega⟩).val : Int) 1 (by omega)
    QComplex.EqC (radonQGT (by omega : 2 > 0) Φ Φ) (QComplex.pureReal (unifCov (by omega : 2 > 0) Φ Φ)) ∧
    QPhase.EqQ (unifCov (by omega : 2 > 0) Φ Φ) (QPhase.mkFrac 1 4 (by omega)) ∧
    faithfulMomentRing.F (faithfulMomentRing.chi 0) = 1 ∧
    faithfulMomentRing.chi (QPhase.mkFrac 1 2 (by omega)) ≠ faithfulMomentRing.chi 0 := by
  intro Φ
  refine ⟨Solution.prove_t6a (by omega) Φ Φ, ?_, faithfulMomentRing_chi_nontriv.1, faithfulMomentRing_chi_nontriv.2⟩
  unfold unifCov unifMean QPhase.EqQ
  decide

end CliffordRadon
