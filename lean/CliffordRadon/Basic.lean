module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

/-!
# Core Foundations for Diagonal Clifford-Hierarchy Stabilizers (`CliffordRadon/Basic.lean`)

Zero-Mathlib, first-principles definitions in Lean 4.35.0:
1. Exact prime arithmetic (`IsPrime`, binomial divisibility `p ∣ binom p k`,
   modular inverse `modInv`, Fermat's Little Theorem).
2. Exact rational phase ring `QPhase` representing `ℚ / ℤ` with congruence `EqMod1`,
   exact finite sums `sumFin`, and exact linear algebra.
3. Vector spaces `Vec p ℓ := Fin ℓ → Fin p`, dot products, coordinate basis vectors,
   and literal discrete difference operators `delta` / `iterDelta`.
4. Literal recursive definition of the diagonal multi-qudit Clifford hierarchy
   `InDiagClifford p ℓ L f`, matching Gottesman–Chuang (1999),
   Cui–Gottesman–Krishna (2017), and Fechisin et al. (`arXiv:2610.00464v1`, Eq. 10).
-/

@[expose] public section

namespace CliffordRadon

/-! ## 1. Prime Arithmetic, Binomials, and Fermat's Little Theorem -/

/-- Standard primality predicate on natural numbers. -/
def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem IsPrime.pos {p : Nat} (hp : IsPrime p) : p > 0 := by have := hp.1; omega
theorem IsPrime.ge_two {p : Nat} (hp : IsPrime p) : p ≥ 2 := hp.1
theorem IsPrime.ne_zero {p : Nat} (hp : IsPrime p) : p ≠ 0 := by have := hp.1; omega

theorem IsPrime.coprime_of_lt {p a : Nat} (hp : IsPrime p) (ha0 : a > 0) (hap : a < p) :
    Nat.gcd a p = 1 := by
  have hdvd : Nat.gcd a p ∣ p := Nat.gcd_dvd_right a p
  rcases hp.2 _ hdvd with h1 | hp_eq
  · exact h1
  · have hle : p ≤ a := by
      rw [← hp_eq]
      exact Nat.le_of_dvd ha0 (Nat.gcd_dvd_left a p)
    omega

theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hcop : Nat.gcd a p = 1 := by
      rcases hp.2 (Nat.gcd a p) (Nat.gcd_dvd_right a p) with h1 | h2
      · exact h1
      · exfalso
        apply ha
        rw [← h2]
        exact Nat.gcd_dvd_left a p
    have hcop' : Nat.Coprime p a := by
      rw [Nat.Coprime, Nat.gcd_comm]
      exact hcop
    exact hcop'.dvd_of_dvd_mul_left h

theorem IsPrime.dvd_pow {p a n : Nat} (hp : IsPrime p) (h : p ∣ a ^ n) : p ∣ a := by
  induction n with
  | zero =>
    simp at h
    have := hp.1
    omega
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rcases hp.dvd_mul h with h1 | h2
    · exact ih h1
    · exact h2

/-- Standard binomial coefficient. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_zero (n : Nat) : binom n 0 = 1 := by cases n <;> rfl

theorem binom_gt {n k : Nat} (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ m => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ c =>
      simp only [binom]
      rw [ih (by omega), ih (by omega)]

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [binom, ih, binom_gt (show k < k + 1 by omega)]

theorem binom_one (n : Nat) : binom n 1 = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [binom, binom_zero, ih]; omega

/-- Pascal absorption identity: `(k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k`. -/
theorem succ_mul_binom_succ (n k : Nat) :
    (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ m => simp [binom]
  | succ m ih =>
    cases k with
    | zero => simp [binom_one, binom_zero]
    | succ j =>
      have h1 := ih (j + 1)
      have h2 := ih j
      simp only [binom] at h1 h2 ⊢
      have hlhs : (j + 2) * (binom m j + binom m (j + 1) + (binom m (j + 1) + binom m (j + 2))) =
          (j + 1) * (binom m j + binom m (j + 1)) + (binom m j + binom m (j + 1)) +
          (j + 2) * (binom m (j + 1) + binom m (j + 2)) := by
        rw [Nat.mul_add, Nat.add_mul (j + 1) 1, Nat.one_mul]
      have hrhs : (m + 1) * binom m j + (binom m j + binom m (j + 1)) +
          (m + 1) * binom m (j + 1) = (m + 2) * (binom m j + binom m (j + 1)) := by
        rw [Nat.mul_add (m + 2), Nat.add_mul (m + 1) 1, Nat.add_mul (m + 1) 1,
            Nat.one_mul, Nat.one_mul]
        omega
      calc (j + 1 + 1) * (binom m j + binom m (j + 1) + (binom m (j + 1) + binom m (j + 2)))
          = (j + 2) * (binom m j + binom m (j + 1) + (binom m (j + 1) + binom m (j + 2))) := rfl
        _ = (j + 1) * (binom m j + binom m (j + 1)) + (binom m j + binom m (j + 1)) +
            (j + 2) * (binom m (j + 1) + binom m (j + 2)) := hlhs
        _ = (m + 1) * binom m j + (binom m j + binom m (j + 1)) +
            (m + 1) * binom m (j + 1) := by rw [h2, h1]
        _ = (m + 2) * (binom m j + binom m (j + 1)) := hrhs

/-- Prime divisibility of middle binomial coefficients: `p ∣ binom p k` for `1 ≤ k < p`. -/
theorem IsPrime.dvd_binom {p k : Nat} (hp : IsPrime p) (hk1 : 1 ≤ k) (hkp : k < p) :
    p ∣ binom p k := by
  have hp1 : (p - 1) + 1 = p := by have := hp.1; omega
  have hk0 : (k - 1) + 1 = k := by omega
  have hid := succ_mul_binom_succ (p - 1) (k - 1)
  rw [hp1, hk0] at hid
  have hdvd : p ∣ k * binom p k := ⟨binom (p - 1) (k - 1), hid⟩
  rcases hp.dvd_mul hdvd with hpk | hpb
  · exfalso
    have := Nat.le_of_dvd (by omega) hpk
    omega
  · exact hpb

/-- Sum of `f 0 + f 1 + ... + f (n - 1)` in `Nat`. -/
def sumNat (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => sumNat k f + f k

theorem sumNat_add (n : Nat) (f g : Nat → Nat) :
    sumNat n (fun i => f i + g i) = sumNat n f + sumNat n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumNat, ih]; omega

theorem sumNat_mul_left (n : Nat) (c : Nat) (f : Nat → Nat) :
    sumNat n (fun i => c * f i) = c * sumNat n f := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih => simp [sumNat, ih, Nat.mul_add]

theorem sumNat_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumNat]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumNat_dvd {p n : Nat} {f : Nat → Nat} (h : ∀ i, i < n → p ∣ f i) :
    p ∣ sumNat n f := by
  induction n with
  | zero => exact Nat.dvd_zero p
  | succ k ih =>
    simp only [sumNat]
    exact Nat.dvd_add (ih (fun i hi => h i (by omega))) (h k (by omega))

theorem sumNat_succ_shift (n : Nat) (f : Nat → Nat) :
    sumNat (n + 1) f = f 0 + sumNat n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih =>
    simp only [sumNat] at ih ⊢
    omega

/-- Binomial theorem in `Nat`: `(a + 1) ^ n = ∑_{k=0}^n binom n k * a ^ k`. -/
theorem nat_succ_pow_binom (a n : Nat) :
    (a + 1) ^ n = sumNat (n + 1) (fun k => binom n k * a ^ k) := by
  induction n with
  | zero => simp [sumNat, binom]
  | succ m ih =>
    rw [Nat.pow_succ, ih, Nat.mul_add, Nat.mul_one]
    -- (sum_{k=0}^m C(m,k) a^k) * a + sum_{k=0}^m C(m,k) a^k
    have hmul : sumNat (m + 1) (fun k => binom m k * a ^ k) * a =
        sumNat (m + 1) (fun k => binom m k * a ^ (k + 1)) := by
      have h1 : ∀ x, x * a = a * x := fun x => Nat.mul_comm x a
      rw [h1, ← sumNat_mul_left]
      apply sumNat_congr
      intro i _
      rw [Nat.pow_succ]
      have : a * (binom m i * a ^ i) = binom m i * (a ^ i * a) := by
        rw [Nat.mul_left_comm, Nat.mul_comm a (a ^ i)]
      exact this
    rw [hmul]
    have hL1 : sumNat (m + 1) (fun k => binom m k * a ^ (k + 1)) =
        sumNat m (fun k => binom m k * a ^ (k + 1)) + a ^ (m + 1) := by
      simp only [sumNat, binom_self, Nat.one_mul]
    have hL2 : sumNat (m + 1) (fun k => binom m k * a ^ k) =
        1 + sumNat m (fun i => binom m (i + 1) * a ^ (i + 1)) := by
      rw [sumNat_succ_shift m (fun k => binom m k * a ^ k)]
      simp only [binom_zero, Nat.pow_zero, Nat.one_mul]
    have hR : sumNat (m + 2) (fun k => binom (m + 1) k * a ^ k) =
        1 + (sumNat m (fun i => binom (m + 1) (i + 1) * a ^ (i + 1)) + a ^ (m + 1)) := by
      rw [sumNat_succ_shift (m + 1)]
      simp only [binom_zero, Nat.pow_zero, Nat.one_mul, sumNat, binom_self]
    have hmid : sumNat m (fun i => binom m i * a ^ (i + 1)) +
        sumNat m (fun i => binom m (i + 1) * a ^ (i + 1)) =
        sumNat m (fun i => binom (m + 1) (i + 1) * a ^ (i + 1)) := by
      rw [← sumNat_add]
      apply sumNat_congr
      intro i _
      simp only [binom, Nat.add_mul]
    rw [hL1, hL2, hR]
    omega

/-- Freshman's dream modulo prime `p`: `(a + 1)^p % p = (a^p + 1) % p`. -/
theorem IsPrime.succ_pow_mod {p : Nat} (hp : IsPrime p) (a : Nat) :
    (a + 1) ^ p % p = (a ^ p + 1) % p := by
  rw [nat_succ_pow_binom a p]
  have hp1 : (p - 1) + 1 = p := by have := hp.1; omega
  have hexpand : sumNat (p + 1) (fun k => binom p k * a ^ k) =
      1 + sumNat (p - 1) (fun i => binom p (i + 1) * a ^ (i + 1)) + a ^ p := by
    simp only [sumNat, binom_self, Nat.one_mul]
    have hshift := sumNat_succ_shift (p - 1) (fun k => binom p k * a ^ k)
    rw [hp1] at hshift
    rw [hshift]
    simp only [binom_zero, Nat.pow_zero, Nat.one_mul]
  rw [hexpand]
  have hdvd : p ∣ sumNat (p - 1) (fun i => binom p (i + 1) * a ^ (i + 1)) := by
    apply sumNat_dvd
    intro i hi
    exact Nat.dvd_mul_right_of_dvd (hp.dvd_binom (by omega) (by omega)) _
  obtain ⟨q, hq⟩ := hdvd
  rw [hq]
  have hrew : 1 + p * q + a ^ p = (a ^ p + 1) + q * p := by
    rw [Nat.mul_comm p q]; omega
  rw [hrew]
  exact Nat.add_mul_mod_self_right (a ^ p + 1) q p

/-- Fermat's Little Theorem: for prime `p`, `a ^ p % p = a % p`. -/
theorem fermat_little_nat {p : Nat} (hp : IsPrime p) (a : Nat) :
    a ^ p % p = a % p := by
  induction a with
  | zero => rw [Nat.zero_pow hp.pos]
  | succ n ih =>
    rw [hp.succ_pow_mod n, Nat.add_mod, ih, ← Nat.add_mod]

/-- Fermat's Little Theorem (nonzero form): if `p ∤ a`, then `a ^ (p - 1) % p = 1`. -/
theorem fermat_little_unit {p a : Nat} (hp : IsPrime p) (ha : a % p ≠ 0) :
    a ^ (p - 1) % p = 1 := by
  have h1 : a ^ p % p = a % p := fermat_little_nat hp a
  have hp1 : (p - 1) + 1 = p := by have := hp.1; omega
  have hmul : (a * a ^ (p - 1)) % p = a % p := by
    rw [Nat.mul_comm, ← Nat.pow_succ, Nat.succ_eq_add_one, hp1]
    exact h1
  have hdvd : p ∣ a * (a ^ (p - 1) + (p - 1)) := by
    have hmod : (a * (a ^ (p - 1) + (p - 1))) % p = 0 := by
      rw [Nat.mul_add, Nat.add_mod, hmul, ← Nat.add_mod]
      have : a + a * (p - 1) = a * p := by
        have := hp.1
        calc a + a * (p - 1) = a * 1 + a * (p - 1) := by rw [Nat.mul_one]
          _ = a * (1 + (p - 1)) := (Nat.mul_add _ _ _).symm
          _ = a * p := by congr 1; omega
      rw [this]
      exact Nat.mul_mod_left a p
    exact Nat.dvd_of_mod_eq_zero hmod
  rcases hp.dvd_mul hdvd with hpa | hpb
  · exfalso; exact ha (Nat.mod_eq_zero_of_dvd hpa)
  · have hmod0 : (a ^ (p - 1) + (p - 1)) % p = 0 := Nat.mod_eq_zero_of_dvd hpb
    have hlt : a ^ (p - 1) % p < p := Nat.mod_lt _ hp.pos
    have hadd : (a ^ (p - 1) % p + (p - 1)) % p = 0 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      exact hmod0
    have hnz : a ^ (p - 1) % p ≠ 0 := by
      intro hzero
      have hpa : p ∣ a := hp.dvd_pow (Nat.dvd_of_mod_eq_zero hzero)
      exact ha (Nat.mod_eq_zero_of_dvd hpa)
    have hp2 := hp.1
    have hsub : a ^ (p - 1) % p + (p - 1) = (a ^ (p - 1) % p - 1) + p := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hadd
    omega

/-- Modular inverse in `Nat` via Fermat's Little Theorem: `a^(p - 2) % p`. -/
def modInv (p a : Nat) : Nat := a ^ (p - 2) % p

theorem modInv_spec {p a : Nat} (hp : IsPrime p) (ha0 : a > 0) (hap : a < p) :
    modInv p a < p ∧ (a * modInv p a) % p = 1 := by
  refine ⟨Nat.mod_lt _ hp.pos, ?_⟩
  unfold modInv
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hp2 : (p - 2) + 1 = p - 1 := by have := hp.1; omega
  rw [Nat.mul_comm, ← Nat.pow_succ, Nat.succ_eq_add_one, hp2]
  have ha_ne : a % p ≠ 0 := by rw [Nat.mod_eq_of_lt hap]; omega
  exact fermat_little_unit hp ha_ne

/-! ## 2. Exact Rational Phase Ring `QPhase` (Representing `ℚ / ℤ`) -/

/-- Exact rational number `num / den` with `den > 0`, representing a phase in `ℚ / ℤ`. -/
structure QPhase where
  num : Int
  den : Nat
  den_pos : den > 0

namespace QPhase

def zero : QPhase := ⟨0, 1, by omega⟩
def ofInt (z : Int) : QPhase := ⟨z, 1, by omega⟩
def mkFrac (num : Int) (den : Nat) (h : den > 0) : QPhase := ⟨num, den, h⟩

def add (a b : QPhase) : QPhase :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
    Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : QPhase) : QPhase := ⟨-a.num, a.den, a.den_pos⟩
def sub (a b : QPhase) : QPhase := add a (neg b)
def zsmul (z : Int) (a : QPhase) : QPhase := ⟨z * a.num, a.den, a.den_pos⟩
def nsmul (n : Nat) (a : QPhase) : QPhase := zsmul (n : Int) a
def divNat (a : QPhase) (d : Nat) (hd : d > 0) : QPhase :=
  ⟨a.num, a.den * d, Nat.mul_pos a.den_pos hd⟩

instance : Add QPhase := ⟨add⟩
instance : Neg QPhase := ⟨neg⟩
instance : Sub QPhase := ⟨sub⟩
instance : Zero QPhase := ⟨zero⟩

/-- Congruence modulo `1` in `ℚ / ℤ`: `a - b ∈ ℤ`. -/
def EqMod1 (a b : QPhase) : Prop :=
  ∃ z : Int, a.num * (b.den : Int) - b.num * (a.den : Int) = z * ((a.den : Int) * (b.den : Int))

/-- Exact equality as rational numbers (`a = b` in `ℚ`). -/
def EqQ (a b : QPhase) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem eqMod1_of_eqQ {a b : QPhase} (h : EqQ a b) : EqMod1 a b :=
  ⟨0, by unfold EqQ at h; omega⟩

theorem eqMod1_refl (a : QPhase) : EqMod1 a a := ⟨0, by simp⟩

theorem eqMod1_symm {a b : QPhase} (h : EqMod1 a b) : EqMod1 b a := by
  obtain ⟨z, hz⟩ := h
  refine ⟨-z, ?_⟩
  have : (b.den : Int) * (a.den : Int) = (a.den : Int) * (b.den : Int) := Int.mul_comm _ _
  rw [this, Int.neg_mul]
  omega

theorem eqMod1_trans {a b c : QPhase} (hab : EqMod1 a b) (hbc : EqMod1 b c) : EqMod1 a c := by
  obtain ⟨z1, hz1⟩ := hab
  obtain ⟨z2, hz2⟩ := hbc
  refine ⟨z1 + z2, ?_⟩
  have hb_ne : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  apply Int.eq_of_mul_eq_mul_right hb_ne
  have h1 : (a.num * (b.den : Int) - b.num * (a.den : Int)) * (c.den : Int) =
            z1 * ((a.den : Int) * (b.den : Int)) * (c.den : Int) := congrArg (· * (c.den : Int)) hz1
  have h2 : (b.num * (c.den : Int) - c.num * (b.den : Int)) * (a.den : Int) =
            z2 * ((b.den : Int) * (c.den : Int)) * (a.den : Int) := congrArg (· * (a.den : Int)) hz2
  have hcomb : (a.num * (c.den : Int) - c.num * (a.den : Int)) * (b.den : Int) =
               (a.num * (b.den : Int) - b.num * (a.den : Int)) * (c.den : Int) +
               (b.num * (c.den : Int) - c.num * (b.den : Int)) * (a.den : Int) := by
    simp only [Int.sub_mul, Int.mul_assoc]
    have t1 : a.num * ((c.den : Int) * (b.den : Int)) = a.num * ((b.den : Int) * (c.den : Int)) := by
      rw [Int.mul_comm (c.den : Int) (b.den : Int)]
    have t2 : c.num * ((a.den : Int) * (b.den : Int)) = c.num * ((b.den : Int) * (a.den : Int)) := by
      rw [Int.mul_comm (a.den : Int) (b.den : Int)]
    have t3 : b.num * ((a.den : Int) * (c.den : Int)) = b.num * ((c.den : Int) * (a.den : Int)) := by
      rw [Int.mul_comm (a.den : Int) (c.den : Int)]
    omega
  rw [hcomb, h1, h2]
  have p1 : (a.den : Int) * (b.den : Int) * (c.den : Int) =
            (a.den : Int) * (c.den : Int) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (c.den : Int), ← Int.mul_assoc]
  have p2 : (b.den : Int) * (c.den : Int) * (a.den : Int) =
            (a.den : Int) * (c.den : Int) * (b.den : Int) := by
    rw [Int.mul_comm ((b.den : Int) * (c.den : Int)) (a.den : Int), ← Int.mul_assoc,
        Int.mul_assoc, Int.mul_comm (b.den : Int) (c.den : Int), ← Int.mul_assoc]
  calc z1 * ((a.den : Int) * (b.den : Int)) * (c.den : Int) +
       z2 * ((b.den : Int) * (c.den : Int)) * (a.den : Int)
      = z1 * ((a.den : Int) * (b.den : Int) * (c.den : Int)) +
        z2 * ((b.den : Int) * (c.den : Int) * (a.den : Int)) := by simp only [Int.mul_assoc]
    _ = z1 * ((a.den : Int) * (c.den : Int) * (b.den : Int)) +
        z2 * ((a.den : Int) * (c.den : Int) * (b.den : Int)) := by rw [p1, p2]
    _ = (z1 + z2) * ((a.den : Int) * (c.den : Int) * (b.den : Int)) := (Int.add_mul _ _ _).symm
    _ = (z1 + z2) * ((a.den : Int) * (c.den : Int)) * (b.den : Int) := by simp only [Int.mul_assoc]

theorem eqMod1_zero_iff (a : QPhase) : EqMod1 a 0 ↔ ∃ z : Int, a.num = z * (a.den : Int) := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    change a.num * (1 : Int) - 0 * (a.den : Int) = z * ((a.den : Int) * (1 : Int)) at hz
    grind
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    change a.num * (1 : Int) - 0 * (a.den : Int) = z * ((a.den : Int) * (1 : Int))
    grind

theorem eqMod1_sub_zero_iff (a b : QPhase) : EqMod1 (a - b) 0 ↔ EqMod1 a b := by
  rw [eqMod1_zero_iff]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    change a.num * (b.den : Int) + (-b.num) * (a.den : Int) = z * ((a.den * b.den : Nat) : Int) at hz
    simp only [Int.natCast_mul, Int.neg_mul] at hz
    omega
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    change a.num * (b.den : Int) + (-b.num) * (a.den : Int) = z * ((a.den * b.den : Nat) : Int)
    simp only [Int.natCast_mul, Int.neg_mul]
    omega

theorem eqMod1_add_congr {a b c d : QPhase} (h1 : EqMod1 a b) (h2 : EqMod1 c d) :
    EqMod1 (a + c) (b + d) := by
  obtain ⟨z1, hz1⟩ := h1
  obtain ⟨z2, hz2⟩ := h2
  refine ⟨z1 + z2, ?_⟩
  change (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int) -
         (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int) =
         (z1 + z2) * (((a.den * c.den : Nat) : Int) * ((b.den * d.den : Nat) : Int))
  simp only [Int.natCast_mul]
  have e1 : (a.num * (b.den : Int) - b.num * (a.den : Int)) * ((c.den : Int) * (d.den : Int)) =
            z1 * ((a.den : Int) * (b.den : Int)) * ((c.den : Int) * (d.den : Int)) :=
    congrArg (· * ((c.den : Int) * (d.den : Int))) hz1
  have e2 : (c.num * (d.den : Int) - d.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int)) =
            z2 * ((c.den : Int) * (d.den : Int)) * ((a.den : Int) * (b.den : Int)) :=
    congrArg (· * ((a.den : Int) * (b.den : Int))) hz2
  -- Expand and match monomials in Int using grind/ring identities
  have hl : (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den : Int) * (d.den : Int)) -
            (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den : Int) * (c.den : Int)) =
            (a.num * (b.den : Int) - b.num * (a.den : Int)) * ((c.den : Int) * (d.den : Int)) +
            (c.num * (d.den : Int) - d.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
    grind
  have hr : z1 * ((a.den : Int) * (b.den : Int)) * ((c.den : Int) * (d.den : Int)) +
            z2 * ((c.den : Int) * (d.den : Int)) * ((a.den : Int) * (b.den : Int)) =
            (z1 + z2) * (((a.den : Int) * (c.den : Int)) * ((b.den : Int) * (d.den : Int))) := by
    grind
  rw [hl, e1, e2, hr]

theorem eqMod1_neg_congr {a b : QPhase} (h : EqMod1 a b) : EqMod1 (-a) (-b) := by
  obtain ⟨z, hz⟩ := h
  refine ⟨-z, ?_⟩
  change (-a.num) * (b.den : Int) - (-b.num) * (a.den : Int) = (-z) * ((a.den : Int) * (b.den : Int))
  grind

theorem eqMod1_sub_congr {a b c d : QPhase} (h1 : EqMod1 a b) (h2 : EqMod1 c d) :
    EqMod1 (a - c) (b - d) :=
  eqMod1_add_congr h1 (eqMod1_neg_congr h2)

theorem eqMod1_zsmul_congr (k : Int) {a b : QPhase} (h : EqMod1 a b) :
    EqMod1 (zsmul k a) (zsmul k b) := by
  obtain ⟨z, hz⟩ := h
  refine ⟨k * z, ?_⟩
  change (k * a.num) * (b.den : Int) - (k * b.num) * (a.den : Int) =
         (k * z) * ((a.den : Int) * (b.den : Int))
  grind

theorem eqMod1_add_comm (a b : QPhase) : EqMod1 (a + b) (b + a) := by
  apply eqMod1_of_eqQ
  change (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((b.den * a.den : Nat) : Int) =
         (b.num * (a.den : Int) + a.num * (b.den : Int)) * ((a.den * b.den : Nat) : Int)
  simp only [Int.natCast_mul]; grind

theorem eqMod1_add_assoc (a b c : QPhase) : EqMod1 ((a + b) + c) (a + (b + c)) := by
  apply eqMod1_of_eqQ
  change ((a.num * (b.den : Int) + b.num * (a.den : Int)) * (c.den : Int) +
          c.num * ((a.den * b.den : Nat) : Int)) * ((a.den * (b.den * c.den) : Nat) : Int) =
         (a.num * ((b.den * c.den : Nat) : Int) +
          (b.num * (c.den : Int) + c.num * (b.den : Int)) * (a.den : Int)) *
          (((a.den * b.den) * c.den : Nat) : Int)
  simp only [Int.natCast_mul]; grind

theorem eqMod1_add_zero (a : QPhase) : EqMod1 (a + 0) a := by
  apply eqMod1_of_eqQ
  change (a.num * (1 : Int) + 0 * (a.den : Int)) * (a.den : Int) =
         a.num * ((a.den * 1 : Nat) : Int)
  simp only [Int.natCast_mul]; grind

theorem eqMod1_zero_add (a : QPhase) : EqMod1 (0 + a) a :=
  eqMod1_trans (eqMod1_add_comm 0 a) (eqMod1_add_zero a)

theorem eqMod1_sub_self (a : QPhase) : EqMod1 (a - a) 0 := by
  rw [eqMod1_sub_zero_iff]; exact eqMod1_refl a

theorem eqMod1_add_sub_cancel (a b : QPhase) : EqMod1 ((a + b) - b) a := by
  apply eqMod1_of_eqQ
  change ((a.num * (b.den : Int) + b.num * (a.den : Int)) * (b.den : Int) +
          (-b.num) * ((a.den * b.den : Nat) : Int)) * (a.den : Int) =
         a.num * (((a.den * b.den) * b.den : Nat) : Int)
  simp only [Int.natCast_mul]; grind

theorem eqMod1_sub_add_cancel (a b : QPhase) : EqMod1 ((a - b) + b) a := by
  apply eqMod1_of_eqQ
  change ((a.num * (b.den : Int) + (-b.num) * (a.den : Int)) * (b.den : Int) +
          b.num * ((a.den * b.den : Nat) : Int)) * (a.den : Int) =
         a.num * (((a.den * b.den) * b.den : Nat) : Int)
  simp only [Int.natCast_mul]; grind

theorem eqMod1_zsmul_add (k : Int) (a b : QPhase) :
    EqMod1 (zsmul k (a + b)) (zsmul k a + zsmul k b) := by
  apply eqMod1_of_eqQ
  change (k * (a.num * (b.den : Int) + b.num * (a.den : Int))) * ((a.den * b.den : Nat) : Int) =
         ((k * a.num) * (b.den : Int) + (k * b.num) * (a.den : Int)) * ((a.den * b.den : Nat) : Int)
  simp only [Int.natCast_mul]; grind

theorem eqMod1_zsmul_sub (k : Int) (a b : QPhase) :
    EqMod1 (zsmul k (a - b)) (zsmul k a - zsmul k b) := by
  apply eqMod1_of_eqQ
  change (k * (a.num * (b.den : Int) + (-b.num) * (a.den : Int))) * ((a.den * b.den : Nat) : Int) =
         ((k * a.num) * (b.den : Int) + (-(k * b.num)) * (a.den : Int)) * ((a.den * b.den : Nat) : Int)
  simp only [Int.natCast_mul]; grind

theorem eqMod1_add_zsmul (k1 k2 : Int) (a : QPhase) :
    EqMod1 (zsmul (k1 + k2) a) (zsmul k1 a + zsmul k2 a) := by
  apply eqMod1_of_eqQ
  change ((k1 + k2) * a.num) * ((a.den * a.den : Nat) : Int) =
         ((k1 * a.num) * (a.den : Int) + (k2 * a.num) * (a.den : Int)) * (a.den : Int)
  simp only [Int.natCast_mul]; grind

theorem eqMod1_mul_zsmul (k1 k2 : Int) (a : QPhase) :
    EqMod1 (zsmul (k1 * k2) a) (zsmul k1 (zsmul k2 a)) := by
  apply eqMod1_of_eqQ
  change ((k1 * k2) * a.num) * (a.den : Int) = (k1 * (k2 * a.num)) * (a.den : Int)
  grind

theorem eqMod1_one_zsmul (a : QPhase) : EqMod1 (zsmul 1 a) a := by
  apply eqMod1_of_eqQ
  change (1 * a.num) * (a.den : Int) = a.num * (a.den : Int)
  grind

theorem eqMod1_zero_zsmul (a : QPhase) : EqMod1 (zsmul 0 a) 0 := by
  apply eqMod1_of_eqQ
  change (0 * a.num) * (1 : Int) = 0 * (a.den : Int)
  grind

theorem eqMod1_neg_one_zsmul (a : QPhase) : EqMod1 (zsmul (-1) a) (-a) := by
  apply eqMod1_of_eqQ
  change ((-1) * a.num) * (a.den : Int) = (-a.num) * (a.den : Int)
  grind

theorem eqMod1_nsmul_divNat (d : Nat) (hd : d > 0) (a : QPhase) :
    EqMod1 (nsmul d (divNat a d hd)) a := by
  apply eqMod1_of_eqQ
  change ((d : Int) * a.num) * (a.den : Int) = a.num * ((a.den * d : Nat) : Int)
  simp only [Int.natCast_mul]; grind

/-- Finite sum over `0..n-1` in `QPhase`. -/
def sumQ (n : Nat) (f : Nat → QPhase) : QPhase :=
  match n with
  | 0 => 0
  | k + 1 => sumQ k f + f k

theorem eqMod1_sumQ_congr {n : Nat} {f g : Nat → QPhase}
    (h : ∀ i, i < n → EqMod1 (f i) (g i)) :
    EqMod1 (sumQ n f) (sumQ n g) := by
  induction n with
  | zero => exact eqMod1_refl 0
  | succ k ih =>
    simp only [sumQ]
    exact eqMod1_add_congr (ih (fun i hi => h i (by omega))) (h k (by omega))

theorem eqMod1_sumQ_zero (n : Nat) : EqMod1 (sumQ n (fun _ => 0)) 0 := by
  induction n with
  | zero => exact eqMod1_refl 0
  | succ k ih =>
    simp only [sumQ]
    exact eqMod1_trans (eqMod1_add_congr ih (eqMod1_refl 0)) (eqMod1_add_zero 0)

theorem eqMod1_sumQ_add (n : Nat) (f g : Nat → QPhase) :
    EqMod1 (sumQ n (fun i => f i + g i)) (sumQ n f + sumQ n g) := by
  induction n with
  | zero => exact eqMod1_symm (eqMod1_add_zero 0)
  | succ k ih =>
    simp only [sumQ]
    have h1 := eqMod1_add_congr ih (eqMod1_refl (f k + g k))
    refine eqMod1_trans h1 ?_
    apply eqMod1_of_eqQ
    generalize sumQ k f = A, sumQ k g = B, f k = C, g k = D
    change (((A.num * (B.den : Int) + B.num * (A.den : Int)) * ((C.den * D.den : Nat) : Int) +
            (C.num * (D.den : Int) + D.num * (C.den : Int)) * ((A.den * B.den : Nat) : Int)) *
            (((A.den * C.den) * (B.den * D.den) : Nat) : Int)) =
           (((A.num * (C.den : Int) + C.num * (A.den : Int)) * ((B.den * D.den : Nat) : Int) +
            (B.num * (D.den : Int) + D.num * (B.den : Int)) * ((A.den * C.den : Nat) : Int)) *
            (((A.den * B.den) * (C.den * D.den) : Nat) : Int))
    simp only [Int.natCast_mul]; grind

theorem eqMod1_sumQ_sub (n : Nat) (f g : Nat → QPhase) :
    EqMod1 (sumQ n (fun i => f i - g i)) (sumQ n f - sumQ n g) := by
  induction n with
  | zero =>
    simp only [sumQ]
    exact eqMod1_symm (eqMod1_sub_self 0)
  | succ k ih =>
    simp only [sumQ]
    have h1 := eqMod1_add_congr ih (eqMod1_refl (f k - g k))
    refine eqMod1_trans h1 ?_
    apply eqMod1_of_eqQ
    generalize sumQ k f = A, sumQ k g = B, f k = C, g k = D
    change (((A.num * (B.den : Int) + (-B.num) * (A.den : Int)) * ((C.den * D.den : Nat) : Int) +
            (C.num * (D.den : Int) + (-D.num) * (C.den : Int)) * ((A.den * B.den : Nat) : Int)) *
            (((A.den * C.den) * (B.den * D.den) : Nat) : Int)) =
           (((A.num * (C.den : Int) + C.num * (A.den : Int)) * ((B.den * D.den : Nat) : Int) +
            (-(B.num * (D.den : Int) + D.num * (B.den : Int))) * ((A.den * C.den : Nat) : Int)) *
            (((A.den * B.den) * (C.den * D.den) : Nat) : Int))
    simp only [Int.natCast_mul]; grind

theorem eqMod1_sumQ_zsmul (n : Nat) (c : Int) (f : Nat → QPhase) :
    EqMod1 (sumQ n (fun i => zsmul c (f i))) (zsmul c (sumQ n f)) := by
  induction n with
  | zero => exact eqMod1_symm (eqMod1_of_eqQ (by change (c * 0) * (1 : Int) = 0 * (1 : Int); grind))
  | succ k ih =>
    simp only [sumQ]
    exact eqMod1_trans (eqMod1_add_congr ih (eqMod1_refl _)) (eqMod1_symm (eqMod1_zsmul_add c _ _))

theorem eqMod1_sumQ_comm (m n : Nat) (f : Nat → Nat → QPhase) :
    EqMod1 (sumQ m (fun i => sumQ n (fun j => f i j)))
           (sumQ n (fun j => sumQ m (fun i => f i j))) := by
  induction m with
  | zero =>
    simp only [sumQ]
    exact eqMod1_symm (eqMod1_sumQ_zero n)
  | succ k ih =>
    simp only [sumQ]
    have h1 := eqMod1_add_congr ih (eqMod1_refl (sumQ n (fun j => f k j)))
    exact eqMod1_trans h1 (eqMod1_symm (eqMod1_sumQ_add n _ _))

theorem eqMod1_sumQ_succ_shift (n : Nat) (f : Nat → QPhase) :
    EqMod1 (sumQ (n + 1) f) (f 0 + sumQ n (fun i => f (i + 1))) := by
  induction n with
  | zero =>
    simp only [sumQ]
    exact eqMod1_trans (eqMod1_zero_add (f 0)) (eqMod1_symm (eqMod1_add_zero (f 0)))
  | succ k ih =>
    simp only [sumQ] at ih ⊢
    exact eqMod1_trans (eqMod1_add_congr ih (eqMod1_refl (f (k + 1))))
      (eqMod1_add_assoc (f 0) _ (f (k + 1)))

theorem eqMod1_sumQ_const (n : Nat) (c : QPhase) :
    EqMod1 (sumQ n (fun _ => c)) (nsmul n c) := by
  induction n with
  | zero => exact eqMod1_symm (eqMod1_zero_zsmul c)
  | succ k ih =>
    simp only [sumQ, nsmul]
    refine eqMod1_trans (eqMod1_add_congr ih (eqMod1_symm (eqMod1_one_zsmul c))) ?_
    have h := eqMod1_add_zsmul (k : Int) 1 c
    have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hcast]
    exact eqMod1_symm h

/-- Sum over a list in `QPhase`. -/
def sumList {α : Type} (xs : List α) (f : α → QPhase) : QPhase :=
  match xs with
  | [] => 0
  | x :: rest => f x + sumList rest f

theorem eqMod1_sumList_congr {α : Type} {xs : List α} {f g : α → QPhase}
    (h : ∀ x, x ∈ xs → EqMod1 (f x) (g x)) :
    EqMod1 (sumList xs f) (sumList xs g) := by
  induction xs with
  | nil => exact eqMod1_refl 0
  | cons a rest ih =>
    simp only [sumList]
    exact eqMod1_add_congr (h a List.mem_cons_self)
      (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

theorem eqMod1_sumList_add {α : Type} (xs : List α) (f g : α → QPhase) :
    EqMod1 (sumList xs (fun x => f x + g x)) (sumList xs f + sumList xs g) := by
  induction xs with
  | nil => exact eqMod1_symm (eqMod1_add_zero 0)
  | cons a rest ih =>
    simp only [sumList]
    have h1 := eqMod1_add_congr (eqMod1_refl (f a + g a)) ih
    refine eqMod1_trans h1 ?_
    apply eqMod1_of_eqQ
    generalize f a = A, g a = B, sumList rest f = C, sumList rest g = D
    change (((A.num * (B.den : Int) + B.num * (A.den : Int)) * ((C.den * D.den : Nat) : Int) +
            (C.num * (D.den : Int) + D.num * (C.den : Int)) * ((A.den * B.den : Nat) : Int)) *
            (((A.den * C.den) * (B.den * D.den) : Nat) : Int)) =
           (((A.num * (C.den : Int) + C.num * (A.den : Int)) * ((B.den * D.den : Nat) : Int) +
            (B.num * (D.den : Int) + D.num * (B.den : Int)) * ((A.den * C.den : Nat) : Int)) *
            (((A.den * B.den) * (C.den * D.den) : Nat) : Int))
    simp only [Int.natCast_mul]; grind

theorem eqMod1_sumList_sub {α : Type} (xs : List α) (f g : α → QPhase) :
    EqMod1 (sumList xs (fun x => f x - g x)) (sumList xs f - sumList xs g) := by
  induction xs with
  | nil => exact eqMod1_symm (eqMod1_sub_self 0)
  | cons a rest ih =>
    simp only [sumList]
    have h1 := eqMod1_add_congr (eqMod1_refl (f a - g a)) ih
    refine eqMod1_trans h1 ?_
    apply eqMod1_of_eqQ
    generalize f a = A, g a = B, sumList rest f = C, sumList rest g = D
    change (((A.num * (B.den : Int) + (-B.num) * (A.den : Int)) * ((C.den * D.den : Nat) : Int) +
            (C.num * (D.den : Int) + (-D.num) * (C.den : Int)) * ((A.den * B.den : Nat) : Int)) *
            (((A.den * C.den) * (B.den * D.den) : Nat) : Int)) =
           (((A.num * (C.den : Int) + C.num * (A.den : Int)) * ((B.den * D.den : Nat) : Int) +
            (-(B.num * (D.den : Int) + D.num * (B.den : Int))) * ((A.den * C.den : Nat) : Int)) *
            (((A.den * B.den) * (C.den * D.den) : Nat) : Int))
    simp only [Int.natCast_mul]; grind

theorem eqMod1_sumList_zero {α : Type} (xs : List α) :
    EqMod1 (sumList xs (fun _ => 0)) 0 := by
  induction xs with
  | nil => exact eqMod1_refl 0
  | cons a rest ih =>
    simp only [sumList]
    exact eqMod1_trans (eqMod1_add_congr (eqMod1_refl 0) ih) (eqMod1_add_zero 0)

theorem eqMod1_sumList_zsmul {α : Type} (xs : List α) (c : Int) (f : α → QPhase) :
    EqMod1 (sumList xs (fun x => zsmul c (f x))) (zsmul c (sumList xs f)) := by
  induction xs with
  | nil => exact eqMod1_symm (eqMod1_of_eqQ (by change (c * 0) * (1 : Int) = 0 * (1 : Int); grind))
  | cons a rest ih =>
    simp only [sumList]
    exact eqMod1_trans (eqMod1_add_congr (eqMod1_refl _) ih) (eqMod1_symm (eqMod1_zsmul_add c _ _))

theorem eqMod1_sumList_comm {α β : Type} (xs : List α) (ys : List β) (f : α → β → QPhase) :
    EqMod1 (sumList xs (fun x => sumList ys (fun y => f x y)))
           (sumList ys (fun y => sumList xs (fun x => f x y))) := by
  induction xs with
  | nil =>
    simp only [sumList]
    exact eqMod1_symm (eqMod1_sumList_zero ys)
  | cons a rest ih =>
    simp only [sumList]
    have h1 := eqMod1_add_congr (eqMod1_refl (sumList ys (fun y => f a y))) ih
    exact eqMod1_trans h1 (eqMod1_symm (eqMod1_sumList_add ys _ _))

theorem eqMod1_sumList_append {α : Type} (xs ys : List α) (f : α → QPhase) :
    EqMod1 (sumList (xs ++ ys) f) (sumList xs f + sumList ys f) := by
  induction xs with
  | nil => simp only [List.nil_append, sumList]; exact eqMod1_symm (eqMod1_zero_add _)
  | cons a rest ih =>
    simp only [List.cons_append, sumList]
    exact eqMod1_trans (eqMod1_add_congr (eqMod1_refl (f a)) ih) (eqMod1_symm (eqMod1_add_assoc _ _ _))

theorem eqMod1_sumList_map {α β : Type} (xs : List α) (g : α → β) (f : β → QPhase) :
    sumList (xs.map g) f = sumList xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp only [List.map_cons, sumList, ih]

theorem eqMod1_sumList_const {α : Type} (xs : List α) (c : QPhase) :
    EqMod1 (sumList xs (fun _ => c)) (nsmul xs.length c) := by
  induction xs with
  | nil => exact eqMod1_symm (eqMod1_zero_zsmul c)
  | cons a rest ih =>
    simp only [sumList, List.length_cons, nsmul]
    refine eqMod1_trans (eqMod1_add_congr (eqMod1_symm (eqMod1_one_zsmul c)) ih) ?_
    have h := eqMod1_add_zsmul 1 (rest.length : Int) c
    have hcast : ((rest.length + 1 : Nat) : Int) = 1 + (rest.length : Int) := by omega
    rw [hcast]
    exact eqMod1_symm h

theorem eqMod1_sumList_ite_const {α : Type} (xs : List α) (P : α → Bool) (c : QPhase) :
    EqMod1 (sumList xs (fun x => if P x then c else 0)) (nsmul (xs.countP P) c) := by
  induction xs with
  | nil => exact eqMod1_symm (eqMod1_zero_zsmul c)
  | cons a rest ih =>
    simp only [sumList, List.countP_cons]
    cases hpa : P a
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact eqMod1_trans (eqMod1_zero_add _) ih
    · simp only [↓reduceIte, nsmul]
      refine eqMod1_trans (eqMod1_add_congr (eqMod1_symm (eqMod1_one_zsmul c)) ih) ?_
      have h := eqMod1_add_zsmul 1 (rest.countP P : Int) c
      have hcast : ((rest.countP P + 1 : Nat) : Int) = 1 + (rest.countP P : Int) := by omega
      rw [hcast]
      exact eqMod1_symm h

end QPhase

/-! ## 3. Vector Spaces `Vec p ℓ := Fin ℓ → Fin p` and Enumeration -/

abbrev Vec (p ℓ : Nat) := Fin ℓ → Fin p

def vecZero (p ℓ : Nat) (hp : p > 0) : Vec p ℓ := fun _ => ⟨0, hp⟩

def vecAdd {p ℓ : Nat} (hp : p > 0) (x y : Vec p ℓ) : Vec p ℓ :=
  fun i => ⟨((x i).val + (y i).val) % p, Nat.mod_lt _ hp⟩

def vecSub {p ℓ : Nat} (hp : p > 0) (x y : Vec p ℓ) : Vec p ℓ :=
  fun i => ⟨((x i).val + p - (y i).val) % p, Nat.mod_lt _ hp⟩

def vecScale {p ℓ : Nat} (hp : p > 0) (c : Nat) (x : Vec p ℓ) : Vec p ℓ :=
  fun i => ⟨(c * (x i).val) % p, Nat.mod_lt _ hp⟩

def vecBasis {p ℓ : Nat} (hp : p > 0) (j : Fin ℓ) : Vec p ℓ :=
  fun i => if i = j then ⟨1 % p, Nat.mod_lt _ hp⟩ else ⟨0, hp⟩

def vecDot {p ℓ : Nat} (hp : p > 0) (w x : Vec p ℓ) : Fin p :=
  ⟨sumNat ℓ (fun i => if h : i < ℓ then (w ⟨i, h⟩).val * (x ⟨i, h⟩).val else 0) % p,
    Nat.mod_lt _ hp⟩

theorem vecAdd_comm {p ℓ : Nat} (hp : p > 0) (x y : Vec p ℓ) :
    vecAdd hp x y = vecAdd hp y x := by
  funext i; apply Fin.ext; simp [vecAdd, Nat.add_comm]

theorem vecAdd_assoc {p ℓ : Nat} (hp : p > 0) (x y z : Vec p ℓ) :
    vecAdd hp (vecAdd hp x y) z = vecAdd hp x (vecAdd hp y z) := by
  funext i; apply Fin.ext
  simp only [vecAdd]
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem vecAdd_zero {p ℓ : Nat} (hp : p > 0) (x : Vec p ℓ) :
    vecAdd hp x (vecZero p ℓ hp) = x := by
  funext i; apply Fin.ext
  simp [vecAdd, vecZero, Nat.mod_eq_of_lt (x i).isLt]

theorem vecScale_zero {p ℓ : Nat} (hp : p > 0) (x : Vec p ℓ) :
    vecScale hp 0 x = vecZero p ℓ hp := by
  funext i; apply Fin.ext; simp [vecScale, vecZero]

theorem vecScale_succ {p ℓ : Nat} (hp : p > 0) (c : Nat) (x : Vec p ℓ) :
    vecScale hp (c + 1) x = vecAdd hp (vecScale hp c x) x := by
  funext i; apply Fin.ext
  simp [vecScale, vecAdd, Nat.add_mul, Nat.one_mul, Nat.add_mod]

theorem vecScale_p {p ℓ : Nat} (hp : p > 0) (x : Vec p ℓ) :
    vecScale hp p x = vecZero p ℓ hp := by
  funext i; apply Fin.ext; simp [vecScale, vecZero]

theorem vecDot_add_right {p ℓ : Nat} (hp : p > 0) (w x y : Vec p ℓ) :
    (vecDot hp w (vecAdd hp x y)).val = ((vecDot hp w x).val + (vecDot hp w y).val) % p := by
  simp only [vecDot]
  rw [← Nat.add_mod, ← sumNat_add]
  have hmod : ∀ n, sumNat n (fun i => if h : i < ℓ then (w ⟨i, h⟩).val * (((x ⟨i, h⟩).val + (y ⟨i, h⟩).val) % p) else 0) % p =
      sumNat n (fun i => (if h : i < ℓ then (w ⟨i, h⟩).val * (x ⟨i, h⟩).val else 0) +
                         (if h : i < ℓ then (w ⟨i, h⟩).val * (y ⟨i, h⟩).val else 0)) % p := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [sumNat]
      rw [Nat.add_mod, ih, ← Nat.add_mod]
      by_cases hk : k < ℓ
      · simp only [hk, ↓reduceDIte]
        rw [Nat.add_mod _ ((w ⟨k, hk⟩).val * _), Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
            Nat.mul_add, ← Nat.add_mod]
      · simp only [hk, ↓reduceDIte]
  exact hmod ℓ

/-! ## 4. Discrete Difference Operator & Literal Diagonal Clifford Hierarchy `InDiagClifford` -/

/-- Exact discrete difference `(Δ_v f)(x) = f(x + v) - f(x)` in `ℚ / ℤ`. -/
def delta {p ℓ : Nat} (hp : p > 0) (v : Vec p ℓ) (f : Vec p ℓ → QPhase) (x : Vec p ℓ) : QPhase :=
  f (vecAdd hp x v) - f x

/-- Iterated `r`-fold discrete difference `Δ_v^r f`. -/
def iterDelta {p ℓ : Nat} (hp : p > 0) (v : Vec p ℓ) : Nat → (Vec p ℓ → QPhase) → (Vec p ℓ → QPhase)
  | 0, f => f
  | r + 1, f => delta hp v (iterDelta hp v r f)

/-- Pointwise equivalence modulo `1` for phase functions. -/
def FunEqMod1 {p ℓ : Nat} (f g : Vec p ℓ → QPhase) : Prop :=
  ∀ x : Vec p ℓ, QPhase.EqMod1 (f x) (g x)

theorem funEqMod1_refl {p ℓ : Nat} (f : Vec p ℓ → QPhase) : FunEqMod1 f f :=
  fun x => QPhase.eqMod1_refl (f x)

theorem funEqMod1_symm {p ℓ : Nat} {f g : Vec p ℓ → QPhase} (h : FunEqMod1 f g) : FunEqMod1 g f :=
  fun x => QPhase.eqMod1_symm (h x)

theorem funEqMod1_trans {p ℓ : Nat} {f g h : Vec p ℓ → QPhase}
    (h1 : FunEqMod1 f g) (h2 : FunEqMod1 g h) : FunEqMod1 f h :=
  fun x => QPhase.eqMod1_trans (h1 x) (h2 x)

/--
Literal recursive definition of the `L`-th level of the diagonal multi-qudit Clifford hierarchy
`𝒞_d^{(L), ℓ}` for prime-dimensional qudits (`Fechisin et al., arXiv:2610.00464v1, Eq. 10`):
- `L = 0`: `D[f]` is a global phase (`f` is constant mod `1`).
- `L + 1`: for every Pauli-X shift `v ∈ ℤ_p^ℓ`, the commutator phase `Δ_v f` lies in `𝒞_d^{(L), ℓ}`.
-/
def InDiagClifford (p ℓ : Nat) (hp : p > 0) : Nat → (Vec p ℓ → QPhase) → Prop
  | 0, f => ∀ x y : Vec p ℓ, QPhase.EqMod1 (f x) (f y)
  | L + 1, f => ∀ v : Vec p ℓ, InDiagClifford p ℓ hp L (delta hp v f)

theorem delta_congr {p ℓ : Nat} (hp : p > 0) (v : Vec p ℓ) {f g : Vec p ℓ → QPhase}
    (h : FunEqMod1 f g) : FunEqMod1 (delta hp v f) (delta hp v g) :=
  fun x => QPhase.eqMod1_sub_congr (h (vecAdd hp x v)) (h x)

theorem inDiagClifford_congr {p ℓ L : Nat} {hp : p > 0} {f g : Vec p ℓ → QPhase}
    (hfg : FunEqMod1 f g) (hf : InDiagClifford p ℓ hp L f) :
    InDiagClifford p ℓ hp L g := by
  induction L generalizing f g with
  | zero =>
    intro x y
    exact QPhase.eqMod1_trans (QPhase.eqMod1_symm (hfg x))
      (QPhase.eqMod1_trans (hf x y) (hfg y))
  | succ k ih =>
    intro v
    exact ih (delta_congr hp v hfg) (hf v)

theorem inDiagClifford_zero_fun {p ℓ L : Nat} (hp : p > 0) :
    InDiagClifford p ℓ hp L (fun _ => 0) := by
  induction L with
  | zero => intro _ _; exact QPhase.eqMod1_refl 0
  | succ k ih =>
    intro v
    exact inDiagClifford_congr (fun _ => QPhase.eqMod1_symm (QPhase.eqMod1_sub_self 0)) ih

theorem inDiagClifford_const {p ℓ L : Nat} (hp : p > 0) (c : QPhase) :
    InDiagClifford p ℓ hp L (fun _ => c) := by
  cases L with
  | zero => intro _ _; exact QPhase.eqMod1_refl c
  | succ k =>
    intro v
    exact inDiagClifford_congr (fun _ => QPhase.eqMod1_symm (QPhase.eqMod1_sub_self c))
      (inDiagClifford_zero_fun hp)

theorem inDiagClifford_mono {p ℓ L : Nat} {hp : p > 0} {f : Vec p ℓ → QPhase}
    (hf : InDiagClifford p ℓ hp L f) : InDiagClifford p ℓ hp (L + 1) f := by
  induction L generalizing f with
  | zero =>
    intro v x y
    have hx : QPhase.EqMod1 (delta hp v f x) 0 := by
      rw [delta, QPhase.eqMod1_sub_zero_iff]; exact hf (vecAdd hp x v) x
    have hy : QPhase.EqMod1 (delta hp v f y) 0 := by
      rw [delta, QPhase.eqMod1_sub_zero_iff]; exact hf (vecAdd hp y v) y
    exact QPhase.eqMod1_trans hx (QPhase.eqMod1_symm hy)
  | succ k ih =>
    intro v
    exact ih (hf v)

theorem inDiagClifford_mono_le {p ℓ L1 L2 : Nat} {hp : p > 0} {f : Vec p ℓ → QPhase}
    (hle : L1 ≤ L2) (hf : InDiagClifford p ℓ hp L1 f) : InDiagClifford p ℓ hp L2 f := by
  induction hle with
  | refl => exact hf
  | step _ ih => exact inDiagClifford_mono ih

theorem inDiagClifford_add {p ℓ L : Nat} {hp : p > 0} {f g : Vec p ℓ → QPhase}
    (hf : InDiagClifford p ℓ hp L f) (hg : InDiagClifford p ℓ hp L g) :
    InDiagClifford p ℓ hp L (fun x => f x + g x) := by
  induction L generalizing f g with
  | zero =>
    intro x y
    exact QPhase.eqMod1_add_congr (hf x y) (hg x y)
  | succ k ih =>
    intro v
    have hcomm : FunEqMod1 (fun x => delta hp v f x + delta hp v g x)
                           (delta hp v (fun x => f x + g x)) := by
      intro x
      dsimp only [delta]
      apply QPhase.eqMod1_of_eqQ
      generalize f (vecAdd hp x v) = A, f x = B, g (vecAdd hp x v) = C, g x = D
      change (((A.num * (B.den : Int) + (-B.num) * (A.den : Int)) * ((C.den * D.den : Nat) : Int) +
              (C.num * (D.den : Int) + (-D.num) * (C.den : Int)) * ((A.den * B.den : Nat) : Int)) *
              (((A.den * C.den) * (B.den * D.den) : Nat) : Int)) =
             (((A.num * (C.den : Int) + C.num * (A.den : Int)) * ((B.den * D.den : Nat) : Int) +
              (-(B.num * (D.den : Int) + D.num * (B.den : Int))) * ((A.den * C.den : Nat) : Int)) *
              (((A.den * B.den) * (C.den * D.den) : Nat) : Int))
      simp only [Int.natCast_mul]; grind
    exact inDiagClifford_congr hcomm (ih (hf v) (hg v))

theorem inDiagClifford_neg {p ℓ L : Nat} {hp : p > 0} {f : Vec p ℓ → QPhase}
    (hf : InDiagClifford p ℓ hp L f) :
    InDiagClifford p ℓ hp L (fun x => -(f x)) := by
  induction L generalizing f with
  | zero => intro x y; exact QPhase.eqMod1_neg_congr (hf x y)
  | succ k ih =>
    intro v
    have hcomm : FunEqMod1 (fun x => -(delta hp v f x)) (delta hp v (fun x => -(f x))) := by
      intro x; dsimp only [delta]; apply QPhase.eqMod1_of_eqQ
      generalize f (vecAdd hp x v) = A, f x = B
      change (-(A.num * (B.den : Int) + (-B.num) * (A.den : Int))) * ((A.den * B.den : Nat) : Int) =
             ((-A.num) * (B.den : Int) + (-(-B.num)) * (A.den : Int)) * ((A.den * B.den : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    exact inDiagClifford_congr hcomm (ih (hf v))

theorem inDiagClifford_sub {p ℓ L : Nat} {hp : p > 0} {f g : Vec p ℓ → QPhase}
    (hf : InDiagClifford p ℓ hp L f) (hg : InDiagClifford p ℓ hp L g) :
    InDiagClifford p ℓ hp L (fun x => f x - g x) :=
  inDiagClifford_add hf (inDiagClifford_neg hg)

theorem inDiagClifford_zsmul {p ℓ L : Nat} {hp : p > 0} (c : Int) {f : Vec p ℓ → QPhase}
    (hf : InDiagClifford p ℓ hp L f) :
    InDiagClifford p ℓ hp L (fun x => QPhase.zsmul c (f x)) := by
  induction L generalizing f with
  | zero => intro x y; exact QPhase.eqMod1_zsmul_congr c (hf x y)
  | succ k ih =>
    intro v
    have hcomm : FunEqMod1 (fun x => QPhase.zsmul c (delta hp v f x))
                           (delta hp v (fun x => QPhase.zsmul c (f x))) := by
      intro x; unfold delta; exact QPhase.eqMod1_zsmul_sub c _ _
    exact inDiagClifford_congr hcomm (ih (hf v))

theorem inDiagClifford_sumQ {p ℓ L n : Nat} {hp : p > 0} {F : Nat → Vec p ℓ → QPhase}
    (hF : ∀ i, i < n → InDiagClifford p ℓ hp L (F i)) :
    InDiagClifford p ℓ hp L (fun x => QPhase.sumQ n (fun i => F i x)) := by
  induction n with
  | zero => exact inDiagClifford_zero_fun hp
  | succ k ih =>
    exact inDiagClifford_add (ih (fun i hi => hF i (by omega))) (hF k (by omega))

theorem inDiagClifford_sumList {α : Type} {p ℓ L : Nat} {hp : p > 0}
    (xs : List α) {F : α → Vec p ℓ → QPhase}
    (hF : ∀ a, a ∈ xs → InDiagClifford p ℓ hp L (F a)) :
    InDiagClifford p ℓ hp L (fun x => QPhase.sumList xs (fun a => F a x)) := by
  induction xs with
  | nil => exact inDiagClifford_zero_fun hp
  | cons a rest ih =>
    exact inDiagClifford_add (hF a List.mem_cons_self)
      (ih (fun b hb => hF b (List.mem_cons_of_mem a hb)))

theorem inDiagClifford_translate {p ℓ L : Nat} {hp : p > 0} (w : Vec p ℓ) {f : Vec p ℓ → QPhase}
    (hf : InDiagClifford p ℓ hp L f) :
    InDiagClifford p ℓ hp L (fun x => f (vecAdd hp x w)) := by
  induction L generalizing f with
  | zero => intro x y; exact hf (vecAdd hp x w) (vecAdd hp y w)
  | succ k ih =>
    intro v
    have hcomm : FunEqMod1 (fun x => delta hp v f (vecAdd hp x w))
                           (delta hp v (fun x => f (vecAdd hp x w))) := by
      intro x; dsimp only [delta]
      rw [vecAdd_assoc hp x w v, vecAdd_comm hp w v, ← vecAdd_assoc hp x v w]
      exact QPhase.eqMod1_refl _
    exact inDiagClifford_congr hcomm (ih (hf v))

theorem inDiagClifford_iterDelta {p ℓ L r : Nat} {hp : p > 0} (v : Vec p ℓ) {f : Vec p ℓ → QPhase}
    (hr : r ≤ L) (hf : InDiagClifford p ℓ hp L f) :
    InDiagClifford p ℓ hp (L - r) (iterDelta hp v r f) := by
  induction r generalizing L with
  | zero => simpa [iterDelta] using hf
  | succ k ih =>
    have h1 := ih (show k ≤ L by omega) hf
    have hLk : L - k = (L - (k + 1)) + 1 := by omega
    rw [hLk] at h1
    exact h1 v

/-- Pullback along any linear functional `λ(x) = w · x` preserves Clifford-hierarchy level! -/
theorem inDiagClifford_pullback_dot {p ℓ L : Nat} {hp : p > 0} (w : Vec p ℓ)
    {f : Vec p 1 → QPhase} (hf : InDiagClifford p 1 hp L f) :
    InDiagClifford p ℓ hp L (fun x => f (fun _ => vecDot hp w x)) := by
  induction L generalizing f with
  | zero => intro x y; exact hf _ _
  | succ k ih =>
    intro v
    let s : Vec p 1 := fun _ => vecDot hp w v
    have hcomm : FunEqMod1 (fun x => delta hp s f (fun _ => vecDot hp w x))
                           (delta hp v (fun x => f (fun _ => vecDot hp w x))) := by
      intro x; dsimp only [delta]
      have harg : vecAdd hp (fun _ => vecDot hp w x) s = (fun _ => vecDot hp w (vecAdd hp x v)) := by
        funext i; apply Fin.ext
        simp only [vecAdd, s, vecDot_add_right]
      rw [harg]
      exact QPhase.eqMod1_refl _
    exact inDiagClifford_congr hcomm (ih (hf s))

end CliffordRadon
