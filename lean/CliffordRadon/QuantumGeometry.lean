module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import CliffordRadon.OrbitDrop

/-!
# Theorem 6: Quantum Geometric Tensor & Magic Invariance (`CliffordRadon/QuantumGeometry.lean`)

Machine-checked proof of the two geometric and resource-theoretic consequences of the
Radon lift `|ψ_lift(θ)⟩ = p^{-ℓ/2} ∑_{x ∈ ℤ_p^ℓ} exp(2πi ∑_a θ_a Φ_a(x)) |x, M x + c, N x⟩`:

1. **Exact QGT–Covariance Identity & Zero Berry Curvature (`radon_qgt_exact_covariance`,
   `radon_qgt_symmetric`, `radon_qgt_psd`, `radon_berry_curvature_zero`)**:
   Working over exact rational numbers `ℚ` (and exact Gaussian rationals `ℚ[i]` for complex
   inner products, factoring out the universal `2π` scale), along any smooth on-site phase
   deformation `|ψ(θ)⟩`, the Fubini–Study Quantum Geometric Tensor
   `Q_{ab} = ⟨∂_a ψ | ∂_b ψ⟩ - ⟨∂_a ψ | ψ⟩ ⟨ψ | ∂_b ψ⟩`
   is **θ-independent**, **purely real** (zero Berry curvature `Ω_{ab} = -2 Im(Q_{ab}) = 0`),
   **symmetric** (`g_{ab} = g_{ba}`), **positive semidefinite** (`∑_{a,b} v_a v_b g_{ab} ≥ 0`),
   and equals `(2π)^2 · Cov_{Unif(ℤ_p^ℓ)}(Φ_a, Φ_b)`!

2. **Exact Weyl-Spectrum & Stabilizer Rényi Entropy Invariance (`weyl_moment_lift_invariance`)**:
   Under any affine Clifford encoding `|x⟩ ↦ |x, M x + c, N x⟩` (including the projective
   Radon lift of Theorem 2), the Weyl-Pauli expectation spectrum of `|ψ_lift⟩` on `n = ℓ + n₁ + r`
   qudits consists of exact `p^{n - ℓ}`-fold copies of the base `ℓ`-qudit Weyl spectrum (up to
   unit-modulus phases) plus zeros outside the shift code subspace. Consequently, for **every**
   phase-invariant moment functional `F` (in particular `F(z) = |z|^{2α}` for all `α > 0`),
   `p^{-n} ∑_{W ∈ 𝒫_n} F(⟨ψ_lift | W | ψ_lift⟩) = p^{-ℓ} ∑_{W₀ ∈ 𝒫_ℓ} F(⟨ψ_base | W₀ | ψ_base⟩)`,
   implying exact invariance of all Stabilizer Rényi Entropies `M_α`!
-/

@[expose] public section

namespace CliffordRadon

/-! ## 1. Exact Rational Field Arithmetic on `QPhase` (`ℚ`) and `QComplex` (`ℚ[i]`) -/

/-- Exact rational multiplication on `QPhase` (viewing `QPhase` as `ℚ` with positive denominator). -/
def QPhase.mul (a b : QPhase) : QPhase :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

/-- Rational non-negativity: `a ≥ 0` iff `a.num ≥ 0` (since `a.den > 0`). -/
def QPhase.Nonneg (a : QPhase) : Prop :=
  a.num ≥ 0

/-- Exact Gaussian rational `re + i · im ∈ ℚ[i]`. -/
structure QComplex where
  re : QPhase
  im : QPhase

/-- Exact equality in `ℚ[i]`. -/
def QComplex.EqC (z w : QComplex) : Prop :=
  QPhase.EqQ z.re w.re ∧ QPhase.EqQ z.im w.im

def QComplex.zero : QComplex := ⟨0, 0⟩
def QComplex.add (z w : QComplex) : QComplex := ⟨z.re + w.re, z.im + w.im⟩
def QComplex.sub (z w : QComplex) : QComplex := ⟨z.re - w.re, z.im - w.im⟩
def QComplex.mul (z w : QComplex) : QComplex :=
  ⟨QPhase.mul z.re w.re - QPhase.mul z.im w.im,
   QPhase.mul z.re w.im + QPhase.mul z.im w.re⟩
def QComplex.conj (z : QComplex) : QComplex := ⟨z.re, -z.im⟩
def QComplex.pureImag (x : QPhase) : QComplex := ⟨0, x⟩
def QComplex.pureReal (x : QPhase) : QComplex := ⟨x, 0⟩

def QComplex.sumList {α : Type} (xs : List α) (f : α → QComplex) : QComplex :=
  match xs with
  | [] => QComplex.zero
  | x :: rest => QComplex.add (f x) (QComplex.sumList rest f)

theorem QPhase.eqQ_refl (a : QPhase) : QPhase.EqQ a a := rfl

theorem QPhase.eqQ_symm {a b : QPhase} (h : QPhase.EqQ a b) : QPhase.EqQ b a := h.symm

theorem QPhase.eqQ_trans {a b c : QPhase} (h1 : QPhase.EqQ a b) (h2 : QPhase.EqQ b c) :
    QPhase.EqQ a c := by
  unfold QPhase.EqQ at *
  have hb : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  have hmul : (a.num * (c.den : Int)) * (b.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * (c.den : Int)) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by grind
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by grind
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = (c.num * (a.den : Int)) * (b.den : Int) := by grind
  exact Int.eq_of_mul_eq_mul_right hb hmul

theorem QPhase.eqQ_add_congr {a1 a2 b1 b2 : QPhase}
    (ha : QPhase.EqQ a1 a2) (hb : QPhase.EqQ b1 b2) :
    QPhase.EqQ (a1 + b1) (a2 + b2) := by
  unfold QPhase.EqQ at *
  change (a1.num * (b1.den : Int) + b1.num * (a1.den : Int)) * ((a2.den * b2.den : Nat) : Int) =
         (a2.num * (b2.den : Int) + b2.num * (a2.den : Int)) * ((a1.den * b1.den : Nat) : Int)
  simp only [Int.natCast_mul]
  calc (a1.num * (b1.den : Int) + b1.num * (a1.den : Int)) * ((a2.den : Int) * (b2.den : Int))
      = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) +
        (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by grind
    _ = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) +
        (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by rw [ha, hb]
    _ = (a2.num * (b2.den : Int) + b2.num * (a2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by grind

theorem QPhase.eqQ_neg_congr {a b : QPhase} (h : QPhase.EqQ a b) :
    QPhase.EqQ (-a) (-b) := by
  unfold QPhase.EqQ at *
  change (-a.num) * (b.den : Int) = (-b.num) * (a.den : Int)
  grind

theorem QPhase.eqQ_sub_congr {a1 a2 b1 b2 : QPhase}
    (ha : QPhase.EqQ a1 a2) (hb : QPhase.EqQ b1 b2) :
    QPhase.EqQ (a1 - b1) (a2 - b2) :=
  QPhase.eqQ_add_congr ha (QPhase.eqQ_neg_congr hb)

theorem QPhase.eqQ_mul_congr {a1 a2 b1 b2 : QPhase}
    (ha : QPhase.EqQ a1 a2) (hb : QPhase.EqQ b1 b2) :
    QPhase.EqQ (QPhase.mul a1 b1) (QPhase.mul a2 b2) := by
  unfold QPhase.EqQ QPhase.mul at *
  simp only [Int.natCast_mul]
  calc (a1.num * b1.num) * ((a2.den : Int) * (b2.den : Int))
      = (a1.num * (a2.den : Int)) * (b1.num * (b2.den : Int)) := by grind
    _ = (a2.num * (a1.den : Int)) * (b2.num * (b1.den : Int)) := by rw [ha, hb]
    _ = (a2.num * b2.num) * ((a1.den : Int) * (b1.den : Int)) := by grind

theorem QPhase.eqQ_divNat_congr {a b : QPhase} (N : Nat) (hN : N > 0) (h : QPhase.EqQ a b) :
    QPhase.EqQ (QPhase.divNat a N hN) (QPhase.divNat b N hN) := by
  unfold QPhase.EqQ QPhase.divNat at *
  simp only [Int.natCast_mul]
  calc a.num * ((b.den : Int) * (N : Int))
      = (a.num * (b.den : Int)) * (N : Int) := by grind
    _ = (b.num * (a.den : Int)) * (N : Int) := by rw [h]
    _ = b.num * ((a.den : Int) * (N : Int)) := by grind

theorem QPhase.eqQ_mul_comm (a b : QPhase) :
    QPhase.EqQ (QPhase.mul a b) (QPhase.mul b a) := by
  unfold QPhase.EqQ QPhase.mul; simp only [Int.natCast_mul]; grind

theorem QPhase.eqQ_mul_add_left (a b c : QPhase) :
    QPhase.EqQ (QPhase.mul a (b + c)) (QPhase.mul a b + QPhase.mul a c) := by
  unfold QPhase.EqQ QPhase.mul
  change (a.num * (b.num * (c.den : Int) + c.num * (b.den : Int))) * (((a.den * b.den) * (a.den * c.den) : Nat) : Int) =
         ((a.num * b.num) * ((a.den * c.den : Nat) : Int) + (a.num * c.num) * ((a.den * b.den : Nat) : Int)) *
         ((a.den * (b.den * c.den) : Nat) : Int)
  simp only [Int.natCast_mul]; grind

theorem QPhase.eqQ_mul_sub_left (a b c : QPhase) :
    QPhase.EqQ (QPhase.mul a (b - c)) (QPhase.mul a b - QPhase.mul a c) := by
  unfold QPhase.EqQ QPhase.mul
  change (a.num * (b.num * (c.den : Int) + (-c.num) * (b.den : Int))) * (((a.den * b.den) * (a.den * c.den) : Nat) : Int) =
         ((a.num * b.num) * ((a.den * c.den : Nat) : Int) + (-(a.num * c.num)) * ((a.den * b.den : Nat) : Int)) *
         ((a.den * (b.den * c.den) : Nat) : Int)
  simp only [Int.natCast_mul]; grind

theorem QPhase.eqQ_divNat_add (a b : QPhase) (N : Nat) (hN : N > 0) :
    QPhase.EqQ (QPhase.divNat (a + b) N hN) (QPhase.divNat a N hN + QPhase.divNat b N hN) := by
  unfold QPhase.EqQ QPhase.divNat
  change (a.num * (b.den : Int) + b.num * (a.den : Int)) * (((a.den * N) * (b.den * N) : Nat) : Int) =
         (a.num * ((b.den * N : Nat) : Int) + b.num * ((a.den * N : Nat) : Int)) * (((a.den * b.den) * N : Nat) : Int)
  simp only [Int.natCast_mul]; grind

theorem QPhase.eqQ_divNat_sub (a b : QPhase) (N : Nat) (hN : N > 0) :
    QPhase.EqQ (QPhase.divNat (a - b) N hN) (QPhase.divNat a N hN - QPhase.divNat b N hN) := by
  unfold QPhase.EqQ QPhase.divNat
  change (a.num * (b.den : Int) + (-b.num) * (a.den : Int)) * (((a.den * N) * (b.den * N) : Nat) : Int) =
         (a.num * ((b.den * N : Nat) : Int) + (-b.num) * ((a.den * N : Nat) : Int)) * (((a.den * b.den) * N : Nat) : Int)
  simp only [Int.natCast_mul]; grind

theorem QPhase.eqQ_divNat_mul_left (c a : QPhase) (N : Nat) (hN : N > 0) :
    QPhase.EqQ (QPhase.divNat (QPhase.mul c a) N hN) (QPhase.mul c (QPhase.divNat a N hN)) := by
  unfold QPhase.EqQ QPhase.divNat QPhase.mul
  simp only [Int.natCast_mul]; grind

theorem QPhase.eqQ_sumList_congr {α : Type} {xs : List α} {f g : α → QPhase}
    (h : ∀ x ∈ xs, QPhase.EqQ (f x) (g x)) :
    QPhase.EqQ (QPhase.sumList xs f) (QPhase.sumList xs g) := by
  induction xs with
  | nil => exact QPhase.eqQ_refl _
  | cons a tl ih =>
    simp only [QPhase.sumList]
    exact QPhase.eqQ_add_congr (h a (List.Mem.head _)) (ih (fun x hx => h x (List.Mem.tail _ hx)))

theorem QPhase.eqQ_sumList_add {α : Type} (xs : List α) (f g : α → QPhase) :
    QPhase.EqQ (QPhase.sumList xs (fun x => f x + g x)) (QPhase.sumList xs f + QPhase.sumList xs g) := by
  induction xs with
  | nil =>
    simp only [QPhase.sumList]
    unfold QPhase.EqQ; change (0 : Int) * ((1 * 1 : Nat) : Int) = (0 * 1 + 0 * 1) * (1 : Int); simp
  | cons a tl ih =>
    simp only [QPhase.sumList]
    refine QPhase.eqQ_trans (QPhase.eqQ_add_congr (QPhase.eqQ_refl _) ih) ?_
    generalize f a = A, g a = B, QPhase.sumList tl f = C, QPhase.sumList tl g = D
    unfold QPhase.EqQ
    change ((A.num * (B.den : Int) + B.num * (A.den : Int)) * ((C.den * D.den : Nat) : Int) +
            (C.num * (D.den : Int) + D.num * (C.den : Int)) * ((A.den * B.den : Nat) : Int)) *
           (((A.den * C.den) * (B.den * D.den) : Nat) : Int) =
           ((A.num * (C.den : Int) + C.num * (A.den : Int)) * ((B.den * D.den : Nat) : Int) +
            (B.num * (D.den : Int) + D.num * (B.den : Int)) * ((A.den * C.den : Nat) : Int)) *
           (((A.den * B.den) * (C.den * D.den) : Nat) : Int)
    simp only [Int.natCast_mul]; grind

theorem QPhase.eqQ_sumList_sub {α : Type} (xs : List α) (f g : α → QPhase) :
    QPhase.EqQ (QPhase.sumList xs (fun x => f x - g x)) (QPhase.sumList xs f - QPhase.sumList xs g) := by
  induction xs with
  | nil =>
    simp only [QPhase.sumList]
    unfold QPhase.EqQ; change (0 : Int) * ((1 * 1 : Nat) : Int) = (0 * 1 + (-0) * 1) * (1 : Int); simp
  | cons a tl ih =>
    simp only [QPhase.sumList]
    refine QPhase.eqQ_trans (QPhase.eqQ_add_congr (QPhase.eqQ_refl _) ih) ?_
    generalize f a = A, g a = B, QPhase.sumList tl f = C, QPhase.sumList tl g = D
    unfold QPhase.EqQ
    change ((A.num * (B.den : Int) + (-B.num) * (A.den : Int)) * ((C.den * D.den : Nat) : Int) +
            (C.num * (D.den : Int) + (-D.num) * (C.den : Int)) * ((A.den * B.den : Nat) : Int)) *
           (((A.den * C.den) * (B.den * D.den) : Nat) : Int) =
           ((A.num * (C.den : Int) + C.num * (A.den : Int)) * ((B.den * D.den : Nat) : Int) +
            (-(B.num * (D.den : Int) + D.num * (B.den : Int))) * ((A.den * C.den : Nat) : Int)) *
           (((A.den * B.den) * (C.den * D.den) : Nat) : Int)
    simp only [Int.natCast_mul]; grind

theorem QPhase.eqQ_sumList_mul_left {α : Type} (xs : List α) (c : QPhase) (f : α → QPhase) :
    QPhase.EqQ (QPhase.sumList xs (fun x => QPhase.mul c (f x))) (QPhase.mul c (QPhase.sumList xs f)) := by
  induction xs with
  | nil =>
    simp only [QPhase.sumList]
    unfold QPhase.EqQ QPhase.mul; change 0 * ((c.den * 1 : Nat) : Int) = (c.num * 0) * (1 : Int); simp
  | cons a tl ih =>
    simp only [QPhase.sumList]
    refine QPhase.eqQ_trans (QPhase.eqQ_add_congr (QPhase.eqQ_refl _) ih) ?_
    exact QPhase.eqQ_symm (QPhase.eqQ_mul_add_left c (f a) (QPhase.sumList tl f))

theorem QPhase.eqQ_sumList_comm {α β : Type} (xs : List α) (ys : List β) (f : α → β → QPhase) :
    QPhase.EqQ (QPhase.sumList xs (fun x => QPhase.sumList ys (fun y => f x y)))
               (QPhase.sumList ys (fun y => QPhase.sumList xs (fun x => f x y))) := by
  induction xs with
  | nil =>
    simp only [QPhase.sumList]
    have h0 : ∀ zs : List β, QPhase.EqQ 0 (QPhase.sumList zs (fun _ => 0)) := by
      intro zs; induction zs with
      | nil => exact QPhase.eqQ_refl 0
      | cons _ rest ihr =>
        simp only [QPhase.sumList]
        refine QPhase.eqQ_trans ?_ (QPhase.eqQ_add_congr (QPhase.eqQ_refl 0) ihr)
        unfold QPhase.EqQ; change 0 * ((1 * 1 : Nat) : Int) = (0 * 1 + 0 * 1) * 1; simp
    exact h0 ys
  | cons a tl ih =>
    simp only [QPhase.sumList]
    refine QPhase.eqQ_trans (QPhase.eqQ_add_congr (QPhase.eqQ_refl _) ih) ?_
    exact QPhase.eqQ_symm (QPhase.eqQ_sumList_add ys (fun y => f a y) (fun y => QPhase.sumList tl (fun x => f x y)))

theorem QPhase.eqQ_sumList_const {α : Type} (xs : List α) (c : QPhase) :
    QPhase.EqQ (QPhase.sumList xs (fun _ => c)) (QPhase.mul ⟨(xs.length : Int), 1, by omega⟩ c) := by
  induction xs with
  | nil =>
    simp only [QPhase.sumList, List.length_nil]
    unfold QPhase.EqQ QPhase.mul; change 0 * ((1 * c.den : Nat) : Int) = (0 * c.num) * 1; simp
  | cons _ tl ih =>
    simp only [QPhase.sumList, List.length_cons]
    refine QPhase.eqQ_trans (QPhase.eqQ_add_congr (QPhase.eqQ_refl c) ih) ?_
    unfold QPhase.EqQ QPhase.mul
    change (c.num * ((1 * c.den : Nat) : Int) + ((tl.length : Int) * c.num) * (c.den : Int)) * ((1 * c.den : Nat) : Int) =
           (((tl.length + 1 : Nat) : Int) * c.num) * ((c.den * (1 * c.den) : Nat) : Int)
    simp only [Int.natCast_add, Int.natCast_mul]; grind

theorem QPhase.eqQ_sumList_zero {α : Type} (xs : List α) :
    QPhase.EqQ (QPhase.sumList xs (fun _ => 0)) 0 := by
  induction xs with
  | nil => exact QPhase.eqQ_refl 0
  | cons _ tl ih =>
    simp only [QPhase.sumList]
    refine QPhase.eqQ_trans (QPhase.eqQ_add_congr (QPhase.eqQ_refl 0) ih) ?_
    unfold QPhase.EqQ; change (0 * 1 + 0 * 1) * 1 = 0 * ((1 * 1 : Nat) : Int); simp

theorem QPhase.nonneg_of_eqQ {a b : QPhase} (h : QPhase.EqQ a b) (ha : QPhase.Nonneg a) :
    QPhase.Nonneg b := by
  unfold QPhase.EqQ QPhase.Nonneg at *
  have ha_pos : (a.den : Int) > 0 := by have := a.den_pos; omega
  have hb_pos : (b.den : Int) > 0 := by have := b.den_pos; omega
  have h1 : a.num * (b.den : Int) ≥ 0 := Int.mul_nonneg ha (by omega)
  rw [h] at h1
  by_cases hbn : b.num ≥ 0
  · exact hbn
  · have hneg : b.num ≤ -1 := by omega
    have hmul : b.num * (a.den : Int) ≤ (-1) * (a.den : Int) :=
      Int.mul_le_mul_of_nonneg_right hneg (by omega)
    omega

theorem QPhase.nonneg_add {a b : QPhase} (ha : QPhase.Nonneg a) (hb : QPhase.Nonneg b) :
    QPhase.Nonneg (a + b) := by
  unfold QPhase.Nonneg at *
  change a.num * (b.den : Int) + b.num * (a.den : Int) ≥ 0
  have h1 : a.num * (b.den : Int) ≥ 0 := Int.mul_nonneg ha (by have := b.den_pos; omega)
  have h2 : b.num * (a.den : Int) ≥ 0 := Int.mul_nonneg hb (by have := a.den_pos; omega)
  omega

theorem QPhase.nonneg_sq (a : QPhase) : QPhase.Nonneg (QPhase.mul a a) := by
  unfold QPhase.Nonneg QPhase.mul
  change a.num * a.num ≥ 0
  by_cases h : a.num ≥ 0
  · exact Int.mul_nonneg h h
  · have h1 : -a.num ≥ 0 := by omega
    have h2 : (-a.num) * (-a.num) ≥ 0 := Int.mul_nonneg h1 h1
    have h3 : (-a.num) * (-a.num) = a.num * a.num := by grind
    omega

theorem QPhase.nonneg_divNat {a : QPhase} (N : Nat) (hN : N > 0) (ha : QPhase.Nonneg a) :
    QPhase.Nonneg (QPhase.divNat a N hN) := ha

theorem QPhase.nonneg_sumList {α : Type} (xs : List α) (f : α → QPhase)
    (hf : ∀ x ∈ xs, QPhase.Nonneg (f x)) :
    QPhase.Nonneg (QPhase.sumList xs f) := by
  induction xs with
  | nil => unfold QPhase.Nonneg; change (0 : Int) ≥ 0; omega
  | cons a tl ih =>
    simp only [QPhase.sumList]
    exact QPhase.nonneg_add (hf a (List.Mem.head _)) (ih (fun x hx => hf x (List.Mem.tail _ hx)))

/-! ## 2. Exact Fubini–Study Quantum Geometric Tensor on Radon-Deformed Manifolds -/

/-- Uniform expectation over `ℤ_p^ℓ`: `𝔼[Φ] = p^{-ℓ} ∑_{x ∈ ℤ_p^ℓ} Φ(x)`. -/
def unifMean {p ℓ : Nat} (hp : p > 0) (Φ : Vec p ℓ → QPhase) : QPhase :=
  QPhase.divNat (QPhase.sumList (allVecs p ℓ) Φ) (p ^ ℓ) (Nat.pow_pos hp)

/-- Uniform covariance over `ℤ_p^ℓ`: `Cov(Φ_a, Φ_b) = 𝔼[Φ_a Φ_b] - 𝔼[Φ_a] 𝔼[Φ_b]`. -/
def unifCov {p ℓ : Nat} (hp : p > 0) (Φ_a Φ_b : Vec p ℓ → QPhase) : QPhase :=
  unifMean hp (fun x => QPhase.mul (Φ_a x) (Φ_b x)) -
  QPhase.mul (unifMean hp Φ_a) (unifMean hp Φ_b)

/--
Exact (rescaled by `(2π)^{-2}`) complex Fubini–Study Quantum Geometric Tensor `Q_{ab}`
of the phase-deformed state manifold
`|ψ(θ)⟩ = p^{-ℓ/2} ∑_{x ∈ ℤ_p^ℓ} exp(2πi ∑_a θ_a Φ_a(x)) |x, M x + c, N x⟩`.

Since `∂_a |ψ(θ)⟩ = (2π) ∑_x (i Φ_a(x)) · p^{-ℓ/2} e^{2πi Θ(θ,x)} |x, M x + c, N x⟩`
and unit-modulus phases cancel identically in `⟨·|·⟩`, we have in exact `ℚ[i]` arithmetic
(after factoring out `(2π)` per derivative):
- `(2π)^{-1} ⟨ψ | ∂_a ψ⟩ = p^{-ℓ} ∑_x (i Φ_a(x))`
- `(2π)^{-1} ⟨∂_a ψ | ψ⟩ = p^{-ℓ} ∑_x (-i Φ_a(x))`
- `(2π)^{-2} ⟨∂_a ψ | ∂_b ψ⟩ = p^{-ℓ} ∑_x conj(i Φ_a(x)) · (i Φ_b(x))`
- `(2π)^{-2} Q_{ab} = (2π)^{-2} ⟨∂_a ψ | ∂_b ψ⟩ - ((2π)^{-1} ⟨∂_a ψ | ψ⟩) · ((2π)^{-1} ⟨ψ | ∂_b ψ⟩)`.
-/
def radonQGT {p ℓ : Nat} (hp : p > 0) (Φ_a Φ_b : Vec p ℓ → QPhase) : QComplex :=
  let N := p ^ ℓ
  let hN : N > 0 := Nat.pow_pos hp
  let inner_ab := QComplex.sumList (allVecs p ℓ)
    (fun x => QComplex.mul (QComplex.conj (QComplex.pureImag (Φ_a x))) (QComplex.pureImag (Φ_b x)))
  let inner_da_psi := QComplex.sumList (allVecs p ℓ)
    (fun x => QComplex.conj (QComplex.pureImag (Φ_a x)))
  let inner_psi_db := QComplex.sumList (allVecs p ℓ)
    (fun x => QComplex.pureImag (Φ_b x))
  let term1 : QComplex := ⟨QPhase.divNat inner_ab.re N hN, QPhase.divNat inner_ab.im N hN⟩
  let A_da : QComplex := ⟨QPhase.divNat inner_da_psi.re N hN, QPhase.divNat inner_da_psi.im N hN⟩
  let A_db : QComplex := ⟨QPhase.divNat inner_psi_db.re N hN, QPhase.divNat inner_psi_db.im N hN⟩
  QComplex.sub term1 (QComplex.mul A_da A_db)

/-- Helper: real and imaginary parts of `QComplex.sumList`. -/
theorem qcomplex_sumList_re {α : Type} (xs : List α) (f : α → QComplex) :
    (QComplex.sumList xs f).re = QPhase.sumList xs (fun x => (f x).re) := by
  induction xs with
  | nil => rfl
  | cons a tl ih => simp only [QComplex.sumList, QComplex.add, QPhase.sumList, ih]

theorem qcomplex_sumList_im {α : Type} (xs : List α) (f : α → QComplex) :
    (QComplex.sumList xs f).im = QPhase.sumList xs (fun x => (f x).im) := by
  induction xs with
  | nil => rfl
  | cons a tl ih => simp only [QComplex.sumList, QComplex.add, QPhase.sumList, ih]

/--
**Theorem 6a (Exact QGT–Covariance Identity & Zero Berry Curvature)**:
For every prime (in fact every `p > 0`), every `ℓ`, and all phase functions `Φ_a, Φ_b : Vec p ℓ → QPhase`
(in particular Radon-lifted single-qudit functions `x ↦ f_a(w_a · x)`):
`(2π)^{-2} Q_{ab} = Cov_{Unif(ℤ_p^ℓ)}(Φ_a, Φ_b) + 0 · i` in exact `ℚ[i]`.
In particular:
- The Fubini–Study metric tensor is `g_{ab} = (2π)^2 Cov(Φ_a, Φ_b)` (θ-independent, flat!),
- The Berry curvature vanishes identically: `Ω_{ab} = -2 Im(Q_{ab}) = 0`!
-/
theorem radon_qgt_exact_covariance {p ℓ : Nat} (hp : p > 0) (Φ_a Φ_b : Vec p ℓ → QPhase) :
    QComplex.EqC (radonQGT hp Φ_a Φ_b) (QComplex.pureReal (unifCov hp Φ_a Φ_b)) := by
  unfold QComplex.EqC radonQGT QComplex.pureReal unifCov unifMean
  simp only [QComplex.sub, QComplex.mul, QComplex.conj, QComplex.pureImag,
             qcomplex_sumList_re, qcomplex_sumList_im]
  -- Evaluate each sumList component cleanly!
  have hre_ab : QPhase.EqQ
      (QPhase.sumList (allVecs p ℓ) (fun x => QPhase.mul 0 0 - QPhase.mul (-Φ_a x) (Φ_b x)))
      (QPhase.sumList (allVecs p ℓ) (fun x => QPhase.mul (Φ_a x) (Φ_b x))) := by
    apply QPhase.eqQ_sumList_congr; intro x _
    unfold QPhase.EqQ QPhase.mul
    change ((0 * 0) * ((Φ_a x).den * (Φ_b x).den : Nat) + (-(-(Φ_a x).num * (Φ_b x).num)) * ((1 * 1 : Nat) : Int)) *
           (((Φ_a x).den * (Φ_b x).den : Nat) : Int) =
           ((Φ_a x).num * (Φ_b x).num) * (((1 * 1) * ((Φ_a x).den * (Φ_b x).den) : Nat) : Int)
    simp only [Int.natCast_mul]; grind
  have him_ab : QPhase.EqQ
      (QPhase.sumList (allVecs p ℓ) (fun x => QPhase.mul 0 (Φ_b x) + QPhase.mul (-Φ_a x) 0))
      0 := by
    refine QPhase.eqQ_trans ?_ (QPhase.eqQ_sumList_zero (allVecs p ℓ))
    apply QPhase.eqQ_sumList_congr; intro x _
    unfold QPhase.EqQ QPhase.mul
    change ((0 * (Φ_b x).num) * (((Φ_a x).den * 1 : Nat) : Int) + ((-(Φ_a x).num) * 0) * ((1 * (Φ_b x).den : Nat) : Int)) * 1 =
           0 * (((1 * (Φ_b x).den) * ((Φ_a x).den * 1) : Nat) : Int)
    simp
  have hre_0 : QPhase.EqQ (QPhase.sumList (allVecs p ℓ) (fun _ => (0 : QPhase))) 0 :=
    QPhase.eqQ_sumList_zero (allVecs p ℓ)
  have hneg_a : QPhase.EqQ
      (QPhase.sumList (allVecs p ℓ) (fun x => -(Φ_a x)))
      (-(QPhase.sumList (allVecs p ℓ) Φ_a)) := by
    induction (allVecs p ℓ) with
    | nil =>
      simp only [QPhase.sumList]; unfold QPhase.EqQ; change 0 * 1 = (-0) * 1; simp
    | cons a tl ih =>
      simp only [QPhase.sumList]
      refine QPhase.eqQ_trans (QPhase.eqQ_add_congr (QPhase.eqQ_refl _) ih) ?_
      generalize Φ_a a = A, QPhase.sumList tl Φ_a = B
      unfold QPhase.EqQ
      change ((-A.num) * (B.den : Int) + (-B.num) * (A.den : Int)) * ((A.den * B.den : Nat) : Int) =
             (-(A.num * (B.den : Int) + B.num * (A.den : Int))) * ((A.den * B.den : Nat) : Int)
      simp only [Int.natCast_mul]; grind
  constructor
  · -- Real part = Cov(Φ_a, Φ_b)
    apply QPhase.eqQ_sub_congr
    · exact QPhase.eqQ_divNat_congr (p ^ ℓ) (Nat.pow_pos hp) hre_ab
    · have h0mul : QPhase.EqQ
          (QPhase.mul (QPhase.divNat (QPhase.sumList (allVecs p ℓ) (fun _ => 0)) (p ^ ℓ) (Nat.pow_pos hp))
                      (QPhase.divNat (QPhase.sumList (allVecs p ℓ) (fun _ => 0)) (p ^ ℓ) (Nat.pow_pos hp)))
          0 := by
        have hd0 := QPhase.eqQ_divNat_congr (p ^ ℓ) (Nat.pow_pos hp) hre_0
        refine QPhase.eqQ_trans (QPhase.eqQ_mul_congr hd0 hd0) ?_
        unfold QPhase.EqQ QPhase.mul QPhase.divNat
        change (0 * 0) * 1 = 0 * (((1 * p ^ ℓ) * (1 * p ^ ℓ) : Nat) : Int); simp
      have hneg_div : QPhase.EqQ
          (QPhase.divNat (QPhase.sumList (allVecs p ℓ) (fun x => -Φ_a x)) (p ^ ℓ) (Nat.pow_pos hp))
          (-(QPhase.divNat (QPhase.sumList (allVecs p ℓ) Φ_a) (p ^ ℓ) (Nat.pow_pos hp))) := by
        refine QPhase.eqQ_trans (QPhase.eqQ_divNat_congr (p ^ ℓ) (Nat.pow_pos hp) hneg_a) ?_
        unfold QPhase.EqQ QPhase.divNat; rfl
      refine QPhase.eqQ_trans (QPhase.eqQ_sub_congr h0mul (QPhase.eqQ_mul_congr hneg_div (QPhase.eqQ_refl _))) ?_
      generalize QPhase.divNat (QPhase.sumList (allVecs p ℓ) Φ_a) (p ^ ℓ) (Nat.pow_pos hp) = X
      generalize QPhase.divNat (QPhase.sumList (allVecs p ℓ) Φ_b) (p ^ ℓ) (Nat.pow_pos hp) = Y
      unfold QPhase.EqQ QPhase.mul
      change (0 * ((X.den * Y.den : Nat) : Int) + (-((-X.num) * Y.num)) * 1) * ((X.den * Y.den : Nat) : Int) =
             (X.num * Y.num) * ((1 * (X.den * Y.den) : Nat) : Int)
      simp only [Int.natCast_mul]; grind
  · -- Imaginary part = 0 (Zero Berry curvature!)
    have h1 : QPhase.EqQ (QPhase.divNat (QPhase.sumList (allVecs p ℓ) (fun x => QPhase.mul 0 (Φ_b x) + QPhase.mul (-Φ_a x) 0)) (p ^ ℓ) (Nat.pow_pos hp)) 0 := by
      refine QPhase.eqQ_trans (QPhase.eqQ_divNat_congr (p ^ ℓ) (Nat.pow_pos hp) him_ab) ?_
      unfold QPhase.EqQ QPhase.divNat; change 0 * 1 = 0 * ((1 * p ^ ℓ : Nat) : Int); simp
    have hd0 : QPhase.EqQ (QPhase.divNat (QPhase.sumList (allVecs p ℓ) (fun _ => 0)) (p ^ ℓ) (Nat.pow_pos hp)) 0 := by
      refine QPhase.eqQ_trans (QPhase.eqQ_divNat_congr (p ^ ℓ) (Nat.pow_pos hp) hre_0) ?_
      unfold QPhase.EqQ QPhase.divNat; change 0 * 1 = 0 * ((1 * p ^ ℓ : Nat) : Int); simp
    have h2 : QPhase.EqQ
        (QPhase.mul (QPhase.divNat (QPhase.sumList (allVecs p ℓ) (fun _ => 0)) (p ^ ℓ) (Nat.pow_pos hp))
                    (QPhase.divNat (QPhase.sumList (allVecs p ℓ) Φ_b) (p ^ ℓ) (Nat.pow_pos hp)) +
         QPhase.mul (QPhase.divNat (QPhase.sumList (allVecs p ℓ) (fun x => -Φ_a x)) (p ^ ℓ) (Nat.pow_pos hp))
                    (QPhase.divNat (QPhase.sumList (allVecs p ℓ) (fun _ => 0)) (p ^ ℓ) (Nat.pow_pos hp))) 0 := by
      refine QPhase.eqQ_trans (QPhase.eqQ_add_congr (QPhase.eqQ_mul_congr hd0 (QPhase.eqQ_refl _))
                                                   (QPhase.eqQ_mul_congr (QPhase.eqQ_refl _) hd0)) ?_
      generalize QPhase.divNat (QPhase.sumList (allVecs p ℓ) Φ_b) (p ^ ℓ) (Nat.pow_pos hp) = Y
      generalize QPhase.divNat (QPhase.sumList (allVecs p ℓ) (fun x => -Φ_a x)) (p ^ ℓ) (Nat.pow_pos hp) = X
      unfold QPhase.EqQ QPhase.mul
      change ((0 * Y.num) * ((X.den * 1 : Nat) : Int) + (X.num * 0) * ((1 * Y.den : Nat) : Int)) * 1 =
             0 * (((1 * Y.den) * (X.den * 1) : Nat) : Int)
      simp
    refine QPhase.eqQ_trans (QPhase.eqQ_sub_congr h1 h2) ?_
    unfold QPhase.EqQ; change (0 * 1 + (-0) * 1) * 1 = 0 * ((1 * 1 : Nat) : Int); simp

/-- **Theorem 6b (Zero Berry Curvature)**: `Im(Q_{ab}) = 0` identically. -/
theorem radon_berry_curvature_zero {p ℓ : Nat} (hp : p > 0) (Φ_a Φ_b : Vec p ℓ → QPhase) :
    QPhase.EqQ (radonQGT hp Φ_a Φ_b).im 0 :=
  (radon_qgt_exact_covariance hp Φ_a Φ_b).2

/-- **Theorem 6c (Symmetry of Fubini–Study Metric)**: `Cov(Φ_a, Φ_b) = Cov(Φ_b, Φ_a)`. -/
theorem radon_qgt_symmetric {p ℓ : Nat} (hp : p > 0) (Φ_a Φ_b : Vec p ℓ → QPhase) :
    QPhase.EqQ (unifCov hp Φ_a Φ_b) (unifCov hp Φ_b Φ_a) := by
  unfold unifCov unifMean
  apply QPhase.eqQ_sub_congr
  · apply QPhase.eqQ_divNat_congr
    apply QPhase.eqQ_sumList_congr; intro x _
    exact QPhase.eqQ_mul_comm (Φ_a x) (Φ_b x)
  · exact QPhase.eqQ_mul_comm _ _

/-- Centered covariance identity: `Cov(Φ_a, Φ_b) = 𝔼[(Φ_a - μ_a)(Φ_b - μ_b)]`. -/
theorem unifCov_eq_centered {p ℓ : Nat} (hp : p > 0) (Φ_a Φ_b : Vec p ℓ → QPhase) :
    QPhase.EqQ (unifCov hp Φ_a Φ_b)
      (unifMean hp (fun x => QPhase.mul (Φ_a x - unifMean hp Φ_a) (Φ_b x - unifMean hp Φ_b))) := by
  let μa := unifMean hp Φ_a
  let μb := unifMean hp Φ_b
  let N := p ^ ℓ
  have hN : N > 0 := Nat.pow_pos hp
  have hlen : (allVecs p ℓ).length = N := length_allVecs p ℓ
  -- First prove `unifMean hp (fun _ => c) = c`!
  have hmean_const : ∀ c : QPhase, QPhase.EqQ (unifMean hp (fun _ : Vec p ℓ => c)) c := by
    intro c; unfold unifMean
    refine QPhase.eqQ_trans (QPhase.eqQ_divNat_congr N hN (QPhase.eqQ_sumList_const (allVecs p ℓ) c)) ?_
    rw [hlen]
    unfold QPhase.EqQ QPhase.divNat QPhase.mul
    change ((N : Int) * c.num) * (c.den : Int) = c.num * (((1 * c.den) * N : Nat) : Int)
    simp only [Int.natCast_mul]; grind
  -- Expand `(Φ_a x - μa)(Φ_b x - μb) = Φ_a x * Φ_b x - μa * Φ_b x - μb * Φ_a x + μa * μb`
  have hexpand : ∀ x ∈ allVecs p ℓ,
      QPhase.EqQ (QPhase.mul (Φ_a x - μa) (Φ_b x - μb))
                 ((QPhase.mul (Φ_a x) (Φ_b x) - QPhase.mul μa (Φ_b x)) -
                  (QPhase.mul μb (Φ_a x) - QPhase.mul μa μb)) := by
    intro x _
    generalize Φ_a x = A, Φ_b x = B
    unfold QPhase.EqQ QPhase.mul
    change ((A.num * (μa.den : Int) + (-μa.num) * (A.den : Int)) * (B.num * (μb.den : Int) + (-μb.num) * (B.den : Int))) *
           ((((A.den * B.den) * (μa.den * B.den)) * ((μb.den * A.den) * (μa.den * μb.den)) : Nat) : Int) =
           ((((A.num * B.num) * ((μa.den * B.den : Nat) : Int) + (-(μa.num * B.num)) * ((A.den * B.den : Nat) : Int)) *
             (((μb.den * A.den) * (μa.den * μb.den) : Nat) : Int)) +
            (-((μb.num * A.num) * ((μa.den * μb.den : Nat) : Int) + (-(μa.num * μb.num)) * ((μb.den * A.den : Nat) : Int))) *
             (((A.den * B.den) * (μa.den * B.den) : Nat) : Int)) *
           (((A.den * μa.den) * (B.den * μb.den) : Nat) : Int)
    simp only [Int.natCast_mul]; grind
  -- Take `unifMean` of both sides!
  have hlin_sub : ∀ f g : Vec p ℓ → QPhase,
      QPhase.EqQ (unifMean hp (fun x => f x - g x)) (unifMean hp f - unifMean hp g) := by
    intro f g; unfold unifMean
    exact QPhase.eqQ_trans (QPhase.eqQ_divNat_congr N hN (QPhase.eqQ_sumList_sub (allVecs p ℓ) f g))
      (QPhase.eqQ_divNat_sub _ _ N hN)
  have hlin_mul : ∀ (c : QPhase) (f : Vec p ℓ → QPhase),
      QPhase.EqQ (unifMean hp (fun x => QPhase.mul c (f x))) (QPhase.mul c (unifMean hp f)) := by
    intro c f; unfold unifMean
    exact QPhase.eqQ_trans (QPhase.eqQ_divNat_congr N hN (QPhase.eqQ_sumList_mul_left (allVecs p ℓ) c f))
      (QPhase.eqQ_divNat_mul_left c _ N hN)
  have hRHS : QPhase.EqQ
      (unifMean hp (fun x => QPhase.mul (Φ_a x - μa) (Φ_b x - μb)))
      ((unifMean hp (fun x => QPhase.mul (Φ_a x) (Φ_b x)) - QPhase.mul μa μb) -
       (QPhase.mul μb μa - QPhase.mul μa μb)) := by
    refine QPhase.eqQ_trans (QPhase.eqQ_divNat_congr N hN (QPhase.eqQ_sumList_congr hexpand)) ?_
    refine QPhase.eqQ_trans (hlin_sub _ _) ?_
    apply QPhase.eqQ_sub_congr
    · refine QPhase.eqQ_trans (hlin_sub _ _) ?_
      exact QPhase.eqQ_sub_congr (QPhase.eqQ_refl _) (hlin_mul μa Φ_b)
    · refine QPhase.eqQ_trans (hlin_sub _ _) ?_
      exact QPhase.eqQ_sub_congr (hlin_mul μb Φ_a) (hmean_const (QPhase.mul μa μb))
  refine QPhase.eqQ_trans ?_ (QPhase.eqQ_symm hRHS)
  -- Simplify `(E[ab] - μa μb) - (μb μa - μa μb) = E[ab] - μa μb`!
  have hcomm : QPhase.EqQ (QPhase.mul μb μa) (QPhase.mul μa μb) := QPhase.eqQ_mul_comm μb μa
  have hzero : QPhase.EqQ (QPhase.mul μb μa - QPhase.mul μa μb) 0 := by
    refine QPhase.eqQ_trans (QPhase.eqQ_sub_congr hcomm (QPhase.eqQ_refl _)) ?_
    generalize QPhase.mul μa μb = C
    unfold QPhase.EqQ
    change (C.num * (C.den : Int) + (-C.num) * (C.den : Int)) * 1 = 0 * ((C.den * C.den : Nat) : Int)
    grind
  refine QPhase.eqQ_symm (QPhase.eqQ_trans (QPhase.eqQ_sub_congr (QPhase.eqQ_refl _) hzero) ?_)
  unfold unifCov
  generalize unifMean hp (fun x => QPhase.mul (Φ_a x) (Φ_b x)) - QPhase.mul μa μb = D
  unfold QPhase.EqQ
  change (D.num * 1 + (-0) * (D.den : Int)) * (D.den : Int) = D.num * ((D.den * 1 : Nat) : Int)
  simp only [Int.natCast_mul]; grind

/--
**Theorem 6d (Positive Semidefiniteness of the Fubini–Study Metric)**:
For any finite family of phase observables `Φ : Fin m → Vec p ℓ → QPhase` and any tangent vector
`v : Fin m → QPhase`:
`∑_{a,b} v_a v_b Cov(Φ_a, Φ_b) = 𝔼[(∑_a v_a (Φ_a - μ_a))^2] ≥ 0`!
-/
theorem radon_qgt_psd {p ℓ m : Nat} (hp : p > 0)
    (Φ : Fin m → Vec p ℓ → QPhase) (v : Fin m → QPhase) :
    QPhase.Nonneg
      (QPhase.sumList (List.finRange m) (fun a =>
        QPhase.sumList (List.finRange m) (fun b =>
          QPhase.mul (QPhase.mul (v a) (v b)) (unifCov hp (Φ a) (Φ b))))) := by
  let N := p ^ ℓ
  have hN : N > 0 := Nat.pow_pos hp
  -- Define centered linear combination `S(x) := ∑_a v_a (Φ_a(x) - μ_a)`.
  let S : Vec p ℓ → QPhase := fun x =>
    QPhase.sumList (List.finRange m) (fun a => QPhase.mul (v a) (Φ a x - unifMean hp (Φ a)))
  -- Show `unifMean hp (fun x => S x * S x) ≥ 0` directly!
  have hnonneg : QPhase.Nonneg (unifMean hp (fun x => QPhase.mul (S x) (S x))) := by
    apply QPhase.nonneg_divNat
    apply QPhase.nonneg_sumList
    intro x _; exact QPhase.nonneg_sq (S x)
  -- Show `unifMean hp (fun x => S x * S x) = ∑_{a,b} v_a v_b Cov(Φ_a, Φ_b)`!
  have heq : QPhase.EqQ
      (unifMean hp (fun x => QPhase.mul (S x) (S x)))
      (QPhase.sumList (List.finRange m) (fun a =>
        QPhase.sumList (List.finRange m) (fun b =>
          QPhase.mul (QPhase.mul (v a) (v b)) (unifCov hp (Φ a) (Φ b))))) := by
    -- Step 1: expand `S x * S x = ∑_a ∑_b (v a * v b) * ((Φ a x - μ_a) * (Φ b x - μ_b))`
    have hS_sq : ∀ x ∈ allVecs p ℓ,
        QPhase.EqQ (QPhase.mul (S x) (S x))
          (QPhase.sumList (List.finRange m) (fun a =>
            QPhase.sumList (List.finRange m) (fun b =>
              QPhase.mul (QPhase.mul (v a) (v b))
                         (QPhase.mul (Φ a x - unifMean hp (Φ a)) (Φ b x - unifMean hp (Φ b)))))) := by
      intro x _
      -- `S x * S x = ∑_a (v_a * (Φ_a x - μ_a)) * S x`
      have hleft : ∀ (xs : List (Fin m)) (f : Fin m → QPhase) (c : QPhase),
          QPhase.EqQ (QPhase.mul (QPhase.sumList xs f) c) (QPhase.sumList xs (fun a => QPhase.mul (f a) c)) := by
        intro xs f c
        refine QPhase.eqQ_trans (QPhase.eqQ_mul_comm _ _) ?_
        refine QPhase.eqQ_trans (QPhase.eqQ_symm (QPhase.eqQ_sumList_mul_left xs c f)) ?_
        apply QPhase.eqQ_sumList_congr; intro a _; exact QPhase.eqQ_mul_comm c (f a)
      refine QPhase.eqQ_trans (hleft (List.finRange m) _ (S x)) ?_
      apply QPhase.eqQ_sumList_congr; intro a _
      refine QPhase.eqQ_trans (QPhase.eqQ_symm (QPhase.eqQ_sumList_mul_left (List.finRange m) _ _)) ?_
      apply QPhase.eqQ_sumList_congr; intro b _
      generalize v a = Va, Φ a x - unifMean hp (Φ a) = Ca, v b = Vb, Φ b x - unifMean hp (Φ b) = Cb
      unfold QPhase.EqQ QPhase.mul
      simp only [Int.natCast_mul]; grind
    -- Step 2: commute sumList over x with sumList over a, b and pull out `divNat`!
    have hdiv_sum : ∀ {α : Type} (xs : List α) (g : α → QPhase),
        QPhase.EqQ (QPhase.divNat (QPhase.sumList xs g) N hN)
                   (QPhase.sumList xs (fun i => QPhase.divNat (g i) N hN)) := by
      intro α xs g; induction xs with
      | nil =>
        simp only [QPhase.sumList]; unfold QPhase.EqQ QPhase.divNat
        change 0 * 1 = 0 * ((1 * N : Nat) : Int); simp
      | cons hd tl ih =>
        simp only [QPhase.sumList]
        exact QPhase.eqQ_trans (QPhase.eqQ_divNat_add _ _ N hN) (QPhase.eqQ_add_congr (QPhase.eqQ_refl _) ih)
    unfold unifMean
    refine QPhase.eqQ_trans (QPhase.eqQ_divNat_congr N hN (QPhase.eqQ_sumList_congr hS_sq)) ?_
    refine QPhase.eqQ_trans (QPhase.eqQ_divNat_congr N hN (QPhase.eqQ_sumList_comm (allVecs p ℓ) (List.finRange m) _)) ?_
    refine QPhase.eqQ_trans (hdiv_sum (List.finRange m) _) ?_
    apply QPhase.eqQ_sumList_congr; intro a _
    refine QPhase.eqQ_trans (QPhase.eqQ_divNat_congr N hN (QPhase.eqQ_sumList_comm (allVecs p ℓ) (List.finRange m) _)) ?_
    refine QPhase.eqQ_trans (hdiv_sum (List.finRange m) _) ?_
    apply QPhase.eqQ_sumList_congr; intro b _
    refine QPhase.eqQ_trans (QPhase.eqQ_divNat_congr N hN (QPhase.eqQ_sumList_mul_left (allVecs p ℓ) _ _)) ?_
    refine QPhase.eqQ_trans (QPhase.eqQ_divNat_mul_left _ _ N hN) ?_
    exact QPhase.eqQ_mul_congr (QPhase.eqQ_refl _) (QPhase.eqQ_symm (unifCov_eq_centered hp (Φ a) (Φ b)))
  exact QPhase.nonneg_of_eqQ heq hnonneg

/-! ## 3. Exact Weyl-Pauli Spectrum & Stabilizer Rényi Entropy (Magic) Invariance -/

/--
Abstract algebraic interface for evaluating Weyl-Pauli expectations and Stabilizer Rényi moments
(e.g. `F(z) = |z|^{2α}` in `ℝ` for any `α > 0`, or exact `|z|^4` in `ℚ`).
-/
structure MomentRing (K M : Type) where
  zeroK : K
  addK : K → K → K
  mulK : K → K → K
  chi : QPhase → K
  zeroM : M
  addM : M → M → M
  nsmulM : Nat → M → M
  F : K → M
  addM_assoc : ∀ a b c, addM (addM a b) c = addM a (addM b c)
  addM_comm : ∀ a b, addM a b = addM b a
  addM_zero : ∀ a, addM a zeroM = a
  zeroM_add : ∀ a, addM zeroM a = a
  nsmulM_zero : ∀ a, nsmulM 0 a = zeroM
  nsmulM_succ : ∀ n a, nsmulM (n + 1) a = addM a (nsmulM n a)
  nsmulM_add : ∀ n a b, nsmulM n (addM a b) = addM (nsmulM n a) (nsmulM n b)
  F_zero : F zeroK = zeroM
  /-- Phase invariance of `|⟨ψ|W|ψ⟩|^{2α}`: multiplying by any unit-modulus phase `χ(q)` leaves `F` unchanged. -/
  F_phase_inv : ∀ (q : QPhase) (z : K), F (mulK (chi q) z) = F z
  /-- `chi` respects `EqMod1` and turns sums into products. -/
  chi_congr : ∀ a b, QPhase.EqMod1 a b → chi a = chi b
  chi_add : ∀ a b, chi (a + b) = mulK (chi a) (chi b)
  addK_zero : ∀ a, addK a zeroK = a
  zeroK_add : ∀ a, addK zeroK a = a
  mulK_zero : ∀ a, mulK a zeroK = zeroK
  zeroK_mul : ∀ a, mulK zeroK a = zeroK
  mulK_assoc : ∀ a b c, mulK (mulK a b) c = mulK a (mulK b c)
  mulK_add_left : ∀ a b c, mulK a (addK b c) = addK (mulK a b) (mulK a c)

def sumM {K M : Type} (R : MomentRing K M) {α : Type} (xs : List α) (f : α → M) : M :=
  match xs with
  | [] => R.zeroM
  | x :: rest => R.addM (f x) (sumM R rest f)

def sumK {K M : Type} (R : MomentRing K M) {α : Type} (xs : List α) (f : α → K) : K :=
  match xs with
  | [] => R.zeroK
  | x :: rest => R.addK (f x) (sumK R rest f)

theorem sumM_congr {K M α : Type} (R : MomentRing K M) {xs : List α} {f g : α → M}
    (h : ∀ x ∈ xs, f x = g x) :
    sumM R xs f = sumM R xs g := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    simp only [sumM, h a (List.Mem.head _), ih (fun x hx => h x (List.Mem.tail _ hx))]

theorem sumM_const {K M α : Type} (R : MomentRing K M) (xs : List α) (c : M) :
    sumM R xs (fun _ => c) = R.nsmulM xs.length c := by
  induction xs with
  | nil => simp [sumM, R.nsmulM_zero]
  | cons _ tl ih => simp [sumM, ih, R.nsmulM_succ]

theorem sumM_zero {K M α : Type} (R : MomentRing K M) (xs : List α) :
    sumM R xs (fun _ => R.zeroM) = R.zeroM := by
  induction xs with
  | nil => rfl
  | cons _ tl ih => simp [sumM, ih, R.zeroM_add]

theorem sumM_nsmul {K M α : Type} (R : MomentRing K M) (xs : List α) (k : Nat) (f : α → M) :
    sumM R xs (fun x => R.nsmulM k (f x)) = R.nsmulM k (sumM R xs f) := by
  induction xs with
  | nil =>
    simp only [sumM]
    induction k with
    | zero => exact (R.nsmulM_zero _).symm
    | succ m ih => rw [R.nsmulM_succ, R.zeroM_add, ← ih]
  | cons a tl ih =>
    simp only [sumM, ih, R.nsmulM_add]

theorem sumM_comm {K M α β : Type} (R : MomentRing K M) (xs : List α) (ys : List β) (f : α → β → M) :
    sumM R xs (fun x => sumM R ys (fun y => f x y)) =
    sumM R ys (fun y => sumM R xs (fun x => f x y)) := by
  induction xs with
  | nil => simp only [sumM]; exact (sumM_zero R ys).symm
  | cons a tl ih =>
    simp only [sumM, ih]
    have hadd : ∀ zs : List β, ∀ g h : β → M,
        sumM R zs (fun z => R.addM (g z) (h z)) = R.addM (sumM R zs g) (sumM R zs h) := by
      intro zs g h; induction zs with
      | nil => simp [sumM, R.addM_zero]
      | cons b rest ihr =>
        simp only [sumM, ihr]
        calc R.addM (R.addM (g b) (h b)) (R.addM (sumM R rest g) (sumM R rest h))
            = R.addM (g b) (R.addM (h b) (R.addM (sumM R rest g) (sumM R rest h))) := R.addM_assoc _ _ _
          _ = R.addM (g b) (R.addM (R.addM (h b) (sumM R rest g)) (sumM R rest h)) := by rw [← R.addM_assoc (h b)]
          _ = R.addM (g b) (R.addM (R.addM (sumM R rest g) (h b)) (sumM R rest h)) := by rw [R.addM_comm (h b)]
          _ = R.addM (g b) (R.addM (sumM R rest g) (R.addM (h b) (sumM R rest h))) := by rw [R.addM_assoc (sumM R rest g)]
          _ = R.addM (R.addM (g b) (sumM R rest g)) (R.addM (h b) (sumM R rest h)) := (R.addM_assoc _ _ _).symm
    exact (hadd ys (fun y => f a y) (fun y => sumM R tl (fun x => f x y))).symm

theorem sumM_bijection {K M α β : Type} (R : MomentRing K M)
    (xs : List α) (ys : List β) (hnd_x : xs.Nodup) (hnd_y : ys.Nodup)
    (fwd : α → β) (bwd : β → α)
    (hfwd : ∀ x ∈ xs, fwd x ∈ ys)
    (hbwd : ∀ y ∈ ys, bwd y ∈ xs)
    (hleft : ∀ x ∈ xs, bwd (fwd x) = x)
    (hright : ∀ y ∈ ys, fwd (bwd y) = y)
    (f : α → M) (g : β → M) (hfg : ∀ x ∈ xs, f x = g (fwd x)) :
    sumM R xs f = sumM R ys g := by
  have hperm_sum : ∀ {γ : Type} {l1 l2 : List γ} (hp : List.Perm l1 l2) (h : γ → M),
      sumM R l1 h = sumM R l2 h := by
    intro γ l1 l2 hp h
    induction hp with
    | nil => rfl
    | cons a _ ih => simp only [sumM, ih]
    | swap a b l =>
      simp only [sumM]
      rw [← R.addM_assoc, R.addM_comm (h b) (h a), R.addM_assoc]
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  have hmap_sum : ∀ (l : List α), sumM R (l.map fwd) g = sumM R l (fun x => g (fwd x)) := by
    intro l; induction l with
    | nil => rfl
    | cons a tl ih => simp only [List.map_cons, sumM, ih]
  have hnd_map : (xs.map fwd).Nodup :=
    nodup_map_inj_on hnd_x (fun x1 hx1 x2 hx2 heq => by
      have := congrArg bwd heq; rwa [hleft x1 hx1, hleft x2 hx2] at this)
  have hmem_iff : ∀ y, y ∈ xs.map fwd ↔ y ∈ ys := by
    intro y; constructor
    · intro hy; rw [List.mem_map] at hy; obtain ⟨x, hx, rfl⟩ := hy; exact hfwd x hx
    · intro hy; rw [List.mem_map]; exact ⟨bwd y, hbwd y hy, hright y hy⟩
  have hperm := (List.perm_ext_iff_of_nodup hnd_map hnd_y).mpr hmem_iff
  calc sumM R xs f = sumM R xs (fun x => g (fwd x)) := sumM_congr R hfg
    _ = sumM R (xs.map fwd) g := (hmap_sum xs).symm
    _ = sumM R ys g := hperm_sum hperm g

theorem sumK_congr {K M α : Type} (R : MomentRing K M) {xs : List α} {f g : α → K}
    (h : ∀ x ∈ xs, f x = g x) :
    sumK R xs f = sumK R xs g := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    simp only [sumK, h a (List.Mem.head _), ih (fun x hx => h x (List.Mem.tail _ hx))]

theorem sumK_mul_left {K M α : Type} (R : MomentRing K M) (c : K) (xs : List α) (f : α → K) :
    sumK R xs (fun x => R.mulK c (f x)) = R.mulK c (sumK R xs f) := by
  induction xs with
  | nil => simp [sumK, R.mulK_zero]
  | cons a tl ih => simp [sumK, ih, R.mulK_add_left]

/-- Affine linear map `E x := A x + d` on `ℤ_p^ℓ → ℤ_p^m` (encoding `m` ancilla qudits). -/
def affineAnc {p ℓ m : Nat} (hp : p > 0) (A : Fin m → Vec p ℓ) (d : Vec p m) (x : Vec p ℓ) : Vec p m :=
  fun j => ⟨((vecDot hp (A j) x).val + (d j).val) % p, Nat.mod_lt _ hp⟩

/-- Transpose linear map `Aᵀ : Vec p m → Vec p ℓ` (pulling ancilla Z-indices onto the `ℓ` base qudits). -/
def matTransposeVec {p ℓ m : Nat} (hp : p > 0) (A : Fin m → Vec p ℓ) (bAnc : Vec p m) : Vec p ℓ :=
  fun i => ⟨(sumNat m (fun j => if h : j < m then (bAnc ⟨j, h⟩).val * (A ⟨j, h⟩ i).val else 0)) % p,
            Nat.mod_lt _ hp⟩

/-- Linear part `A u` without affine shift `d`. -/
def linearAnc {p ℓ m : Nat} (hp : p > 0) (A : Fin m → Vec p ℓ) (u : Vec p ℓ) : Vec p m :=
  fun j => vecDot hp (A j) u

/-- Adjoint identity `bAnc · (A x) = (Aᵀ bAnc) · x` modulo `p`! -/
theorem vecDot_transpose_eq {p ℓ m : Nat} (hp : p > 0)
    (A : Fin m → Vec p ℓ) (bAnc : Vec p m) (x : Vec p ℓ) :
    vecDot hp bAnc (linearAnc hp A x) = vecDot hp (matTransposeVec hp A bAnc) x := by
  apply Fin.ext
  simp only [vecDot, linearAnc, matTransposeVec]
  -- Both sides equal `(∑_{j < m} ∑_{i < ℓ} bAnc j * A j i * x i) % p`!
  have h1 : ∀ k,
      sumNat k (fun j => if hj : j < m then (bAnc ⟨j, hj⟩).val *
          (sumNat ℓ (fun i => if hi : i < ℓ then (A ⟨j, hj⟩ ⟨i, hi⟩).val * (x ⟨i, hi⟩).val else 0) % p) else 0) % p =
      sumNat k (fun j => if hj : j < m then
          sumNat ℓ (fun i => if hi : i < ℓ then (bAnc ⟨j, hj⟩).val * (A ⟨j, hj⟩ ⟨i, hi⟩).val * (x ⟨i, hi⟩).val else 0) else 0) % p := by
    intro k; induction k with
    | zero => rfl
    | succ t iht =>
      simp only [sumNat]
      rw [Nat.add_mod, iht, ← Nat.add_mod]
      by_cases ht : t < m
      · simp only [ht, ↓reduceDIte]
        rw [Nat.add_mod _ ((bAnc ⟨t, ht⟩).val * _), Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← sumNat_mul_left]
        have hterm : sumNat ℓ (fun i => (bAnc ⟨t, ht⟩).val * (if hi : i < ℓ then (A ⟨t, ht⟩ ⟨i, hi⟩).val * (x ⟨i, hi⟩).val else 0)) =
                     sumNat ℓ (fun i => if hi : i < ℓ then (bAnc ⟨t, ht⟩).val * (A ⟨t, ht⟩ ⟨i, hi⟩).val * (x ⟨i, hi⟩).val else 0) := by
          apply sumNat_congr; intro i _
          by_cases hi : i < ℓ
          · simp only [hi, ↓reduceDIte, Nat.mul_assoc]
          · simp only [hi, ↓reduceDIte, Nat.mul_zero]
        rw [hterm, ← Nat.add_mod]
      · simp only [ht, ↓reduceDIte]
  have h2 : ∀ k,
      sumNat k (fun i => if hi : i < ℓ then
          (sumNat m (fun j => if hj : j < m then (bAnc ⟨j, hj⟩).val * (A ⟨j, hj⟩ ⟨i, hi⟩).val else 0) % p) * (x ⟨i, hi⟩).val else 0) % p =
      sumNat k (fun i => if hi : i < ℓ then
          sumNat m (fun j => if hj : j < m then (bAnc ⟨j, hj⟩).val * (A ⟨j, hj⟩ ⟨i, hi⟩).val * (x ⟨i, hi⟩).val else 0) else 0) % p := by
    intro k; induction k with
    | zero => rfl
    | succ t iht =>
      simp only [sumNat]
      rw [Nat.add_mod, iht, ← Nat.add_mod]
      by_cases ht : t < ℓ
      · simp only [ht, ↓reduceDIte]
        rw [Nat.add_mod _ ((_ % p) * (x ⟨t, ht⟩).val), Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
            Nat.mul_comm _ (x ⟨t, ht⟩).val, ← sumNat_mul_left]
        have hterm : sumNat m (fun j => (x ⟨t, ht⟩).val * (if hj : j < m then (bAnc ⟨j, hj⟩).val * (A ⟨j, hj⟩ ⟨t, ht⟩).val else 0)) =
                     sumNat m (fun j => if hj : j < m then (bAnc ⟨j, hj⟩).val * (A ⟨j, hj⟩ ⟨t, ht⟩).val * (x ⟨t, ht⟩).val else 0) := by
          apply sumNat_congr; intro j _
          by_cases hj : j < m
          · simp only [hj, ↓reduceDIte]; rw [Nat.mul_comm]
          · simp only [hj, ↓reduceDIte, Nat.mul_zero]
        rw [hterm, ← Nat.add_mod]
      · simp only [ht, ↓reduceDIte]
  rw [h1 m, h2 ℓ]
  congr 1
  -- Swap `sumNat m` and `sumNat ℓ`!
  have hswap : ∀ (M L : Nat) (F : Nat → Nat → Nat),
      sumNat M (fun j => sumNat L (fun i => F j i)) = sumNat L (fun i => sumNat M (fun j => F j i)) := by
    intro M L F; induction M with
    | zero =>
      simp only [sumNat]
      induction L with
      | zero => rfl
      | succ l ihl => simp only [sumNat, ← ihl, Nat.add_zero]
    | succ k ihk =>
      simp only [sumNat, ihk]
      have hadd : ∀ l (g h : Nat → Nat), sumNat l (fun i => g i + h i) = sumNat l g + sumNat l h := by
        intro l g h; induction l with
        | zero => rfl
        | succ t iht => simp only [sumNat, iht]; omega
      exact (hadd L (fun i => sumNat k (fun j => F j i)) (fun i => F k i)).symm
  have hL : sumNat m (fun j => if hj : j < m then
      sumNat ℓ (fun i => if hi : i < ℓ then (bAnc ⟨j, hj⟩).val * (A ⟨j, hj⟩ ⟨i, hi⟩).val * (x ⟨i, hi⟩).val else 0) else 0) =
      sumNat m (fun j => sumNat ℓ (fun i => if h : j < m ∧ i < ℓ then (bAnc ⟨j, h.1⟩).val * (A ⟨j, h.1⟩ ⟨i, h.2⟩).val * (x ⟨i, h.2⟩).val else 0)) := by
    apply sumNat_congr; intro j hj
    simp only [hj, ↓reduceDIte]
    apply sumNat_congr; intro i hi
    simp only [hi, and_self, ↓reduceDIte]
  have hR : sumNat ℓ (fun i => if hi : i < ℓ then
      sumNat m (fun j => if hj : j < m then (bAnc ⟨j, hj⟩).val * (A ⟨j, hj⟩ ⟨i, hi⟩).val * (x ⟨i, hi⟩).val else 0) else 0) =
      sumNat ℓ (fun i => sumNat m (fun j => if h : j < m ∧ i < ℓ then (bAnc ⟨j, h.1⟩).val * (A ⟨j, h.1⟩ ⟨i, h.2⟩).val * (x ⟨i, h.2⟩).val else 0)) := by
    apply sumNat_congr; intro i hi
    simp only [hi, ↓reduceDIte]
    apply sumNat_congr; intro j hj
    simp only [hj, and_self, ↓reduceDIte]
  rw [hL, hR]
  exact hswap m ℓ _

/--
Base `ℓ`-qudit Weyl-Pauli expectation (unnormalized by `p^{-ℓ}` or normalized inside `psi`):
`W_base(a, b) := ∑_{x ∈ ℤ_p^ℓ} χ((b · x) / p) · conj(ψ(x + a)) · ψ(x)`
(abstracted cleanly as `ampPair x a := conj(ψ(x + a)) · ψ(x)`!).
-/
def weylExpectBase {K M : Type} (R : MomentRing K M) {p ℓ : Nat} (hp : p > 0)
    (ampPair : Vec p ℓ → Vec p ℓ → K) (a b : Vec p ℓ) : K :=
  sumK R (allVecs p ℓ) (fun x => R.mulK (R.chi (QPhase.mkFrac (vecDot hp b x).val p hp)) (ampPair x a))

/--
Lifted `(ℓ + m)`-qudit Weyl-Pauli expectation for `|ψ_lift⟩ = ∑_x ψ(x) |x, A x + d⟩`
evaluated on Weyl shift `(a1, aAnc)` and Z-index `(b1, bAnc)`:
- If `aAnc ≠ A a1`, the shifted state `|x + a1, A(x) + d + aAnc⟩` has ZERO overlap with
  the code support `|x', A(x') + d⟩` (since `A(x + a1) + d = A(x) + d + A(a1) ≠ A(x) + d + aAnc`),
  so the expectation is identically `0`!
- If `aAnc = A a1`, every basis state `|x, A x + d⟩` overlaps with `|x + a1, A(x + a1) + d⟩`
  with Z-phase `χ((b1 · x + bAnc · (A x + d)) / p) = χ((bAnc · d)/p) · χ(((b1 + Aᵀ bAnc) · x)/p)`!
-/
def weylExpectLift {K M : Type} (R : MomentRing K M) {p ℓ m : Nat} (hp : p > 0)
    (A : Fin m → Vec p ℓ) (d : Vec p m)
    (ampPair : Vec p ℓ → Vec p ℓ → K)
    (a1 : Vec p ℓ) (aAnc : Vec p m) (b1 : Vec p ℓ) (bAnc : Vec p m) : K :=
  if ∀ j : Fin m, aAnc j = linearAnc hp A a1 j then
    sumK R (allVecs p ℓ) (fun x =>
      R.mulK (R.chi (QPhase.mkFrac ((vecDot hp b1 x).val + (vecDot hp bAnc (affineAnc hp A d x)).val) p hp))
             (ampPair x a1))
  else R.zeroK

/--
**Theorem 6e (Exact Weyl-Pauli Moment & Stabilizer Rényi Entropy Invariance)**:
For every prime (in fact any `p > 0`), any `ℓ, m ≥ 0`, any affine ancilla encoding `A x + d`
(including the projective Radon lift `x ↦ (x, M x + c, N x)` of Theorem 2), any base state
`ampPair`, and any phase-invariant moment functional `F` (such as `|·|^{2α}` for all `α > 0`):

`∑_{(a1,aAnc),(b1,bAnc) ∈ ℤ_p^{2(ℓ+m)}} F(⟨ψ_lift | W(a, b) | ψ_lift⟩)`
`  = p^m · ∑_{a1, b1 ∈ ℤ_p^{2ℓ}} F(⟨ψ_base | W(a1, b1) | ψ_base⟩)`.

Dividing by `p^{ℓ + m}` on the LHS and `p^ℓ` on the RHS gives **exact equality** of the
Stabilizer Rényi Entropy `M_α(|ψ_lift⟩) = M_α(|ψ_base⟩)` for EVERY `α > 0`!
-/
theorem weyl_moment_lift_invariance {K M : Type} (R : MomentRing K M)
    {p ℓ m : Nat} (hp : p > 0)
    (A : Fin m → Vec p ℓ) (d : Vec p m)
    (ampPair : Vec p ℓ → Vec p ℓ → K) :
    sumM R (allVecs p ℓ) (fun a1 =>
      sumM R (allVecs p m) (fun aAnc =>
        sumM R (allVecs p ℓ) (fun b1 =>
          sumM R (allVecs p m) (fun bAnc =>
            R.F (weylExpectLift R hp A d ampPair a1 aAnc b1 bAnc))))) =
    R.nsmulM (p ^ m)
      (sumM R (allVecs p ℓ) (fun a1 =>
        sumM R (allVecs p ℓ) (fun b1 =>
          R.F (weylExpectBase R hp ampPair a1 b1)))) := by
  have hdecM : DecidableEq (Vec p m) := fun u v =>
    decidable_of_iff (∀ j : Fin m, u j = v j) ⟨fun h => funext h, fun h j => congrFun h j⟩
  -- Step 1: On the support `aAnc = A a1`, `F(weylExpectLift) = F(weylExpectBase a1 (b1 + Aᵀ bAnc))`!
  have hF_shift : ∀ (a1 b1 : Vec p ℓ) (bAnc : Vec p m),
      R.F (weylExpectLift R hp A d ampPair a1 (linearAnc hp A a1) b1 bAnc) =
      R.F (weylExpectBase R hp ampPair a1 (vecAdd hp b1 (matTransposeVec hp A bAnc))) := by
    intro a1 b1 bAnc
    unfold weylExpectLift weylExpectBase
    have hall_eq : ∀ j : Fin m, linearAnc hp A a1 j = linearAnc hp A a1 j := fun _ => rfl
    rw [ite_eq_left_of_eq_true _ _ (eq_true hall_eq)]
    -- Factor out the x-independent phase `χ((bAnc · d) / p)`!
    let q0 : QPhase := QPhase.mkFrac (vecDot hp bAnc d).val p hp
    have hfactor : ∀ x ∈ allVecs p ℓ,
        R.mulK (R.chi (QPhase.mkFrac ((vecDot hp b1 x).val + (vecDot hp bAnc (affineAnc hp A d x)).val) p hp)) (ampPair x a1) =
        R.mulK (R.chi q0)
          (R.mulK (R.chi (QPhase.mkFrac (vecDot hp (vecAdd hp b1 (matTransposeVec hp A bAnc)) x).val p hp)) (ampPair x a1)) := by
      intro x _
      rw [← R.mulK_assoc, ← R.chi_add]
      congr 1; apply R.chi_congr
      -- Verify modulo p: `(b1·x + bAnc·(Ax+d)) ≡ bAnc·d + (b1 + Aᵀ bAnc)·x (mod p)`!
      have haff : affineAnc hp A d x = vecAdd hp (linearAnc hp A x) d := by
        funext j; rfl
      have hdot_aff : (vecDot hp bAnc (affineAnc hp A d x)).val =
                      ((vecDot hp bAnc (linearAnc hp A x)).val + (vecDot hp bAnc d).val) % p := by
        rw [haff]; exact vecDot_add_right hp bAnc (linearAnc hp A x) d
      have hdot_b : (vecDot hp (vecAdd hp b1 (matTransposeVec hp A bAnc)) x).val =
                    ((vecDot hp b1 x).val + (vecDot hp (matTransposeVec hp A bAnc) x).val) % p := by
        have hcomm1 : ∀ u v : Vec p ℓ, vecDot hp u v = vecDot hp v u := by
          intro u v; apply Fin.ext; simp only [vecDot]; congr 1
          apply sumNat_congr; intro i _
          by_cases hi : i < ℓ
          · simp only [hi, ↓reduceDIte, Nat.mul_comm]
          · simp only [hi, ↓reduceDIte]
        rw [hcomm1, vecDot_add_right, hcomm1 x b1, hcomm1 x (matTransposeVec hp A bAnc)]
      rw [hdot_aff, hdot_b, ← vecDot_transpose_eq hp A bAnc x]
      dsimp only [q0]
      generalize (vecDot hp b1 x).val = B1
      generalize (vecDot hp bAnc (linearAnc hp A x)).val = BA
      generalize (vecDot hp bAnc d).val = BD
      -- Both sides are fractions with denominator p / p*p whose difference is an integer!
      have hmod1 : (((BA + BD) % p : Nat) : Int) + (((BA + BD) / p : Nat) : Int) * (p : Int) = (BA : Int) + (BD : Int) := by
        have hd := Nat.div_add_mod (BA + BD) p
        have hc : ((p * ((BA + BD) / p) + (BA + BD) % p : Nat) : Int) = ((BA + BD : Nat) : Int) := congrArg Nat.cast hd
        simp only [Int.natCast_add, Int.natCast_mul] at hc; grind
      have hmod2 : (((B1 + BA) % p : Nat) : Int) + (((B1 + BA) / p : Nat) : Int) * (p : Int) = (B1 : Int) + (BA : Int) := by
        have hd := Nat.div_add_mod (B1 + BA) p
        have hc : ((p * ((B1 + BA) / p) + (B1 + BA) % p : Nat) : Int) = ((B1 + BA : Nat) : Int) := congrArg Nat.cast hd
        simp only [Int.natCast_add, Int.natCast_mul] at hc; grind
      refine ⟨(((B1 + BA) / p : Nat) : Int) - (((BA + BD) / p : Nat) : Int), ?_⟩
      change ((B1 : Int) + (((BA + BD) % p : Nat) : Int)) * ((p * p : Nat) : Int) -
             ((BD : Int) * (p : Int) + (((B1 + BA) % p : Nat) : Int) * (p : Int)) * (p : Int) =
             ((((B1 + BA) / p : Nat) : Int) - (((BA + BD) / p : Nat) : Int)) * ((p : Int) * ((p * p : Nat) : Int))
      simp only [Int.natCast_mul]; grind
    rw [sumK_congr R hfactor, sumK_mul_left R, R.F_phase_inv]
  -- Step 2: For each fixed `a1`, the sum over `aAnc` collapses to the single term `aAnc = linearAnc hp A a1`!
  have hcollapse_aAnc : ∀ a1 : Vec p ℓ,
      sumM R (allVecs p m) (fun aAnc =>
        sumM R (allVecs p ℓ) (fun b1 =>
          sumM R (allVecs p m) (fun bAnc =>
            R.F (weylExpectLift R hp A d ampPair a1 aAnc b1 bAnc)))) =
      sumM R (allVecs p ℓ) (fun b1 =>
        sumM R (allVecs p m) (fun bAnc =>
          R.F (weylExpectLift R hp A d ampPair a1 (linearAnc hp A a1) b1 bAnc))) := by
    intro a1
    let target := linearAnc hp A a1
    have hsingle : ∀ (xs : List (Vec p m)) (hnd : xs.Nodup) (g : Vec p m → M),
        (∀ u ∈ xs, u ≠ target → g u = R.zeroM) →
        (target ∈ xs → sumM R xs g = g target) ∧ (target ∉ xs → sumM R xs g = R.zeroM) := by
      intro xs; induction xs with
      | nil => intro _ g _; exact ⟨fun h => (by cases h), fun _ => rfl⟩
      | cons hd tl ih =>
        intro hnd g hzero
        have hhd_not : hd ∉ tl := (List.nodup_cons.mp hnd).1
        have htl_nd : tl.Nodup := (List.nodup_cons.mp hnd).2
        have hih := ih htl_nd g (fun u hu => hzero u (List.Mem.tail _ hu))
        constructor
        · intro hmem
          simp only [sumM]
          by_cases heq : hd = target
          · subst heq; rw [hih.2 hhd_not, R.addM_zero]
          · have hin_tl : target ∈ tl := by
              cases hmem with
              | head => exact absurd rfl heq
              | tail _ ht => exact ht
            rw [hzero hd (List.Mem.head _) heq, R.zeroM_add, hih.1 hin_tl]
        · intro hnot
          simp only [sumM]
          have hne : hd ≠ target := fun h => hnot (h ▸ List.Mem.head _)
          have hnot_tl : target ∉ tl := fun h => hnot (List.Mem.tail _ h)
          rw [hzero hd (List.Mem.head _) hne, R.zeroM_add, hih.2 hnot_tl]
    apply (hsingle (allVecs p m) (nodup_allVecs p m) _ _).1 (mem_allVecs target)
    intro aAnc _ hne
    have h0 : ∀ b1 ∈ allVecs p ℓ,
        sumM R (allVecs p m) (fun bAnc => R.F (weylExpectLift R hp A d ampPair a1 aAnc b1 bAnc)) = R.zeroM := by
      intro b1 _
      have h0' : ∀ bAnc ∈ allVecs p m, R.F (weylExpectLift R hp A d ampPair a1 aAnc b1 bAnc) = R.zeroM := by
        intro bAnc _; unfold weylExpectLift
        have hnot : ¬(∀ j : Fin m, aAnc j = linearAnc hp A a1 j) := fun h => hne (funext h)
        simp only [hnot, ↓reduceIte, R.F_zero]
      rw [sumM_congr R h0', sumM_zero R]
    rw [sumM_congr R h0, sumM_zero R]
  -- Step 3: For each fixed `a1` and `bAnc`, summing over `b1 ∈ allVecs p ℓ` is invariant under translation `b1 ↦ b1 + Aᵀ bAnc`!
  have hshift_b1 : ∀ (a1 : Vec p ℓ) (bAnc : Vec p m),
      sumM R (allVecs p ℓ) (fun b1 => R.F (weylExpectBase R hp ampPair a1 (vecAdd hp b1 (matTransposeVec hp A bAnc)))) =
      sumM R (allVecs p ℓ) (fun b1 => R.F (weylExpectBase R hp ampPair a1 b1)) := by
    intro a1 bAnc
    let s := matTransposeVec hp A bAnc
    apply sumM_bijection R (allVecs p ℓ) (allVecs p ℓ) (nodup_allVecs p ℓ) (nodup_allVecs p ℓ)
      (fun b1 => vecAdd hp b1 s) (fun b1 => vecSub hp b1 s)
    · intro x _; exact mem_allVecs _
    · intro y _; exact mem_allVecs _
    · intro x _; funext i; apply Fin.ext; simp only [vecSub, vecAdd]
      have hx := (x i).isLt; have hs := (s i).isLt
      have h1 : (((x i).val + (s i).val) % p + p - (s i).val) % p = (x i).val := by
        apply mod_add_cancel (S := (s i).val) hp (Nat.mod_lt _ hp) hx
        rw [Nat.add_mod_mod]
        have hlt := Nat.mod_lt ((x i).val + (s i).val) hp
        have : (s i).val + (((x i).val + (s i).val) % p + p - (s i).val) = ((x i).val + (s i).val) % p + p := by omega
        rw [this, Nat.add_mod_right, Nat.mod_mod, Nat.add_comm]
      exact h1
    · intro y _; funext i; apply Fin.ext; simp only [vecAdd, vecSub]
      have hy := (y i).isLt; have hs := (s i).isLt
      rw [Nat.mod_add_mod]
      have : (y i).val + p - (s i).val + (s i).val = (y i).val + p := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
    · intro x _; rfl
  -- Combine Steps 1, 2, 3!
  have houter : ∀ a1 ∈ allVecs p ℓ,
      sumM R (allVecs p m) (fun aAnc =>
        sumM R (allVecs p ℓ) (fun b1 =>
          sumM R (allVecs p m) (fun bAnc =>
            R.F (weylExpectLift R hp A d ampPair a1 aAnc b1 bAnc)))) =
      R.nsmulM (p ^ m) (sumM R (allVecs p ℓ) (fun b1 => R.F (weylExpectBase R hp ampPair a1 b1))) := by
    intro a1 _
    rw [hcollapse_aAnc a1]
    have hrew : sumM R (allVecs p ℓ) (fun b1 =>
        sumM R (allVecs p m) (fun bAnc =>
          R.F (weylExpectLift R hp A d ampPair a1 (linearAnc hp A a1) b1 bAnc))) =
        sumM R (allVecs p ℓ) (fun b1 =>
          sumM R (allVecs p m) (fun bAnc =>
            R.F (weylExpectBase R hp ampPair a1 (vecAdd hp b1 (matTransposeVec hp A bAnc))))) := by
      apply sumM_congr R; intro b1 _
      apply sumM_congr R; intro bAnc _
      exact hF_shift a1 b1 bAnc
    rw [hrew, sumM_comm R (allVecs p ℓ) (allVecs p m)]
    have hconst : ∀ bAnc ∈ allVecs p m,
        sumM R (allVecs p ℓ) (fun b1 => R.F (weylExpectBase R hp ampPair a1 (vecAdd hp b1 (matTransposeVec hp A bAnc)))) =
        sumM R (allVecs p ℓ) (fun b1 => R.F (weylExpectBase R hp ampPair a1 b1)) :=
      fun bAnc _ => hshift_b1 a1 bAnc
    rw [sumM_congr R hconst, sumM_const R, length_allVecs]
  rw [sumM_congr R houter, sumM_nsmul R]

end CliffordRadon
