module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import CliffordRadon.RadonUniversality

/-!
# Theorems 4 & 5: TQD Canonical Lower Bound & 1D SPT Else–Nayak Boundary Obstruction (`CliffordRadon/TQDObstruction.lean`)

Addresses the explicit open problems in Section V of Fechisin, Cooney, Raja, Albert, Williamson,
Kawagoe, and Musser (`arXiv:2610.00464v1`, Conjecture I.2 / Conjecture V.4):

## Theorem 4 (`tqd_canonical_exact_level`)
For **every prime `p`**, the canonical Type-I twisted quantum double (TQD) tetrahedron ground-state
phase on `S²` (`G = ℤ_p`, 3-cocycle `ω_I(a, b, c) = exp(2πi a · C_p(b, c) / p)` where
`C_p(b, c) = ⌊(b + c)/p⌋` is the modular carry) satisfies:
1. **Exact Upper Bound**: `φ_{ω_I} ∈ 𝒞_d^{(p + 1), 3}` (via Kummer–Lucas + Vandermonde + `NewtonLift`).
2. **Exact Lower Bound**: `φ_{ω_I} ∉ 𝒞_d^{(p), 3}` (via `Δ_{e_1}^{p-1} Δ_{e_2} Δ_{e_0} φ_{ω_I}(0) ≡ 1/p ≢ 0 (mod 1)`).

## Theorem 5 (1D SPT Dual of Conjecture I.2 / V.4 — Complete & Exact at `k = p`)
- **5a (`exponent_p_collapse`)**: For every prime `p` and `k ≤ p - 1`, any `h = χ(α) X(v) D[f]`
  with `f ∈ 𝒞_d^{(k), N}` has `h^p = χ(p α + (N_v f)(0)) · I`, and admitting a nonzero `+1`
  eigenstate forces `h^p = I` identically; for `k ≤ p - 2` and `f(0) ≡ 0`, `N_v f ≡ 0 (mod 1)`.
- **5b (`onsite_phase_stripping`)**: For every prime `p` and `k ≤ p - 1`, every `φ ∈ 𝒞_d^{(k+1), ℓ}`
  decomposes as strictly on-site linear `c_0 + ∑_i c_i x_i` (`p² · c_i ≡ 0`) plus a pure `μ_p` phase.
- **5c (`else_nayak_typeI_typeII_vanishing`)**: For every prime `p` and `1 ≤ k ≤ p - 1`, BOTH
  Type-I (`U_M(g)^p ∈ U(1)·I`) and Type-II (`N_w γ_{g,h} ≡ 0`) Else–Nayak invariants vanish!
- **5d (`else_nayak_k_eq_p_saturation`)**: At `k = p`, the nearest-neighbor carry symmetry
  `U(1) = X(1) D[∑ C_p(x_i, (x_{i+1}-x_i) mod p) / p]` lies in `X𝒞_d^{(p)}`, satisfies
  `U_{ring}(1)^p = I`, satisfies `U_M(1)^p = Z_0^{-1} Z_{L-1}`, and has nontrivial endpoint
  commutator phase `-1/p ≢ 0 (mod 1)`!
-/

@[expose] public section

namespace CliffordRadon

/-! ## 1. Vandermonde's Identity and Kummer–Lucas Carry Congruence `C_p(b, c) ≡ binom (b+c) p (mod p)` -/

/-- Modular carry bit `C_p(b, c) := (b + c) / p ∈ {0, 1}` for `0 ≤ b, c < p`. -/
def modCarry (p b c : Nat) : Nat := (b + c) / p

/-- Vandermonde's convolution identity: `binom (a + b) n = ∑_{j=0}^n binom a j * binom b (n - j)`. -/
theorem binom_vandermonde (a b n : Nat) :
    binom (a + b) n = sumNat (n + 1) (fun j => binom a j * binom b (n - j)) := by
  induction a generalizing n with
  | zero =>
    rw [Nat.zero_add]
    have hsplit : ∀ k, sumNat (k + 1) (fun j => binom 0 j * binom b (n - j)) = binom b n := by
      intro k; induction k with
      | zero => simp [sumNat, binom]
      | succ m ihm =>
        change sumNat (m + 1) (fun j => binom 0 j * binom b (n - j)) + binom 0 (m + 1) * binom b (n - (m + 1)) = binom b n
        rw [ihm]; simp [binom]
    exact (hsplit n).symm
  | succ a iha =>
    cases n with
    | zero => simp [binom, sumNat]
    | succ m =>
      rw [Nat.succ_add, binom, iha (m + 1), iha m]
      rw [sumNat_succ_shift (m + 1) (fun j => binom (a + 1) j * binom b (m + 1 - j))]
      rw [sumNat_succ_shift (m + 1) (fun j => binom a j * binom b (m + 1 - j))]
      have h0 : binom (a + 1) 0 * binom b (m + 1 - 0) = binom a 0 * binom b (m + 1 - 0) := by
        simp [binom_zero]
      have hrest : sumNat (m + 1) (fun k => binom (a + 1) (k + 1) * binom b (m + 1 - (k + 1))) =
          sumNat (m + 1) (fun k => binom a k * binom b (m - k)) +
          sumNat (m + 1) (fun k => binom a (k + 1) * binom b (m - k)) := by
        rw [← sumNat_add]
        apply sumNat_congr; intro k _
        have hsub : m + 1 - (k + 1) = m - k := by omega
        rw [hsub, binom, Nat.add_mul]
      have htail : sumNat (m + 1) (fun k => binom a (k + 1) * binom b (m + 1 - (k + 1))) =
          sumNat (m + 1) (fun k => binom a (k + 1) * binom b (m - k)) := by
        apply sumNat_congr; intro k _
        have hsub : m + 1 - (k + 1) = m - k := by omega
        rw [hsub]
      rw [h0, hrest, htail]; omega

/-- Binomial row-step identity: `(n + 1 - m) * binom (n + 1) m = (n + 1) * binom n m` for `m ≤ n`. -/
theorem sub_mul_binom_succ (n m : Nat) (hm : m ≤ n) :
    (n + 1 - m) * binom (n + 1) m = (n + 1) * binom n m := by
  induction n generalizing m with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0; simp [binom_zero]
  | succ u ihu =>
    cases m with
    | zero => simp [binom_zero]
    | succ s =>
      by_cases hsu : s + 1 ≤ u
      · have h2 : (u + 1 - s) * binom (u + 1) s = (u + 1) * binom u s := ihu s (by omega)
        have h3 : (u + 1 - (s + 1)) * binom (u + 1) (s + 1) = (u + 1) * binom u (s + 1) := ihu (s + 1) hsu
        have hsub1 : u + 1 + 1 - (s + 1) = u + 1 - s := by omega
        have hsub2 : u + 1 - s = (u + 1 - (s + 1)) + 1 := by omega
        have hb1 : binom (u + 2) (s + 1) = binom (u + 1) s + binom (u + 1) (s + 1) := rfl
        have hb2 : binom (u + 1) (s + 1) = binom u s + binom u (s + 1) := rfl
        calc (u + 1 + 1 - (s + 1)) * binom (u + 2) (s + 1)
            = (u + 1 - s) * (binom (u + 1) s + binom (u + 1) (s + 1)) := by rw [hsub1, hb1]
          _ = (u + 1 - s) * binom (u + 1) s + ((u + 1 - (s + 1)) + 1) * binom (u + 1) (s + 1) := by
              rw [Nat.mul_add, hsub2]
          _ = (u + 1) * binom u s + ((u + 1) * binom u (s + 1) + binom (u + 1) (s + 1)) := by
              rw [h2, Nat.add_mul (u + 1 - (s + 1)) 1, Nat.one_mul, h3]
          _ = (u + 1) * (binom u s + binom u (s + 1)) + binom (u + 1) (s + 1) := by
              rw [Nat.mul_add]; omega
          _ = (u + 1 + 1) * binom (u + 1) (s + 1) := by
              rw [← hb2, Nat.add_mul (u + 1) 1, Nat.one_mul]
      · have heq : s = u := by omega
        subst heq
        have hsub1 : s + 1 + 1 - (s + 1) = 1 := by omega
        have hb_s1 : ∀ t, binom (t + 1) t = t + 1 := by
          intro t; induction t with
          | zero => rfl
          | succ w ihw => rw [binom, binom_self, ihw]
        rw [hsub1, Nat.one_mul, binom_self, Nat.mul_one]
        exact hb_s1 (s + 1)

/--
**Kummer–Lucas Carry Congruence**: For every prime `p` and all `0 ≤ b, c < p`,
`modCarry p b c % p = binom (b + c) p % p`.
-/
theorem modCarry_congr_binom {p : Nat} (hp : IsPrime p) (b c : Nat) (hb : b < p) (hc : c < p) :
    modCarry p b c % p = binom (b + c) p % p := by
  unfold modCarry
  by_cases hlt : b + c < p
  · have hdiv : (b + c) / p = 0 := Nat.div_eq_of_lt hlt
    have hbin : binom (b + c) p = 0 := binom_gt hlt
    rw [hdiv, hbin]
  · have hdiv : (b + c) / p = 1 := by
      have hd := Nat.div_add_mod (b + c) p
      have hml := Nat.mod_lt (b + c) hp.pos
      have hge1 : (b + c) / p ≥ 1 := by
        cases hq : (b + c) / p with
        | zero => rw [hq, Nat.mul_zero, Nat.zero_add] at hd; omega
        | succ _ => omega
      have hlt2 : (b + c) / p < 2 := by
        by_cases h2 : (b + c) / p ≥ 2
        · have hm : p * ((b + c) / p) ≥ p * 2 := Nat.mul_le_mul_left p h2
          have hp2' : p * 2 = p + p := by omega
          omega
        · omega
      omega
    rw [hdiv, Nat.mod_eq_of_lt (show 1 < p by have := hp.1; omega)]
    have hlucas : ∀ r, r < p → binom (p + r) p % p = 1 := by
      intro r; induction r with
      | zero =>
        intro _; rw [Nat.add_zero, binom_self, Nat.mod_eq_of_lt (show 1 < p by have := hp.1; omega)]
      | succ k ihk =>
        intro hk
        have hstep : (k + 1) * binom (p + k + 1) p = (p + k + 1) * binom (p + k) p := by
          have hsub : p + k + 1 - p = k + 1 := by omega
          have := sub_mul_binom_succ (p + k) p (by omega)
          rwa [hsub] at this
        have hmod : ((k + 1) * binom (p + k + 1) p) % p = ((p + k + 1) * binom (p + k) p) % p :=
          congrArg (· % p) hstep
        rw [Nat.mul_mod (p + k + 1), ihk (by omega), Nat.mul_one, Nat.mod_mod] at hmod
        have hpk : (p + k + 1) % p = k + 1 := by
          have hrew : p + k + 1 = (k + 1) + p := by omega
          rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
        rw [hpk] at hmod
        let inv := modInv p (k + 1)
        have hinv := modInv_spec hp (by omega : k + 1 > 0) hk
        have hmul := congrArg (fun t => (inv * t) % p) hmod
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
            Nat.mul_comm inv (k + 1), Nat.mul_mod ((k + 1) * inv), hinv.2,
            Nat.one_mul, Nat.mod_mod] at hmul
        rwa [← Nat.add_assoc]
    have hr_lt : b + c - p < p := by omega
    have hrew : b + c = p + (b + c - p) := by omega
    rw [hrew]
    exact (hlucas (b + c - p) hr_lt).symm

/-! ## 2. Theorem 4: Exact Clifford Level `p + 1` of the Canonical TQD Type-I Ground State -/

/-- Canonical Type-I twisted quantum double (TQD) tetrahedron ground-state phase on `ℤ_p^3`:
`φ_{ω_I}(a, b, c) := a · C_p(b, c) / p (mod 1)`. -/
def tqdTypeIPhase {p : Nat} (hp : p > 0) (x : Vec p 3) : QPhase :=
  QPhase.mkFrac (((x ⟨0, by omega⟩).val * modCarry p (x ⟨1, by omega⟩).val (x ⟨2, by omega⟩).val : Nat) : Int) p hp

/--
**Theorem 4 (Canonical TQD Wavefunction Exact Level `p + 1` — Open Problem of Section V of `arXiv:2610.00464v1`)**:
For **every prime `p`**, the canonical Type-I TQD ground-state phase `φ_{ω_I}(a, b, c) = a · C_p(b, c) / p`:
1. Lies in `𝒞_d^{(p + 1), 3}` (exact upper bound via Kummer–Lucas + Vandermonde + `NewtonLift`), AND
2. Does NOT lie in `𝒞_d^{(p), 3}` (exact lower bound via `Δ_{e_1}^{p-1} Δ_{e_2} Δ_{e_0} φ_{ω_I}(0) ≡ 1/p ≢ 0 (mod 1)`).
-/
theorem tqd_canonical_exact_level {p : Nat} (hp : IsPrime p) :
    InDiagClifford p 3 hp.pos (p + 1) (tqdTypeIPhase hp.pos) ∧
    ¬ InDiagClifford p 3 hp.pos p (tqdTypeIPhase hp.pos) := by
  constructor
  · -- PART 1 (Upper Bound): Express `φ_{ω_I}` modulo 1 as `∑_{r=0}^{p-2} a * binom b (r+1) * binom c (p - (r+1)) / p`!
    let term : Nat → Vec p 3 → QPhase := fun j x =>
      let a : Vec p 3 := fun i =>
        if i.val = 0 then ⟨1, by have := hp.1; omega⟩
        else if i.val = 1 then ⟨j % p, Nat.mod_lt _ hp.pos⟩
        else ⟨(p - j) % p, Nat.mod_lt _ hp.pos⟩
      binomPhase hp.pos a 1 x
    have hcongr_sum : ∀ x : Vec p 3,
        QPhase.EqMod1 (tqdTypeIPhase hp.pos x)
          (QPhase.sumQ (p - 1) (fun r => term (r + 1) x)) := by
      intro x
      let a0 := (x ⟨0, by omega⟩).val
      let b0 := (x ⟨1, by omega⟩).val
      let c0 := (x ⟨2, by omega⟩).val
      have hterm_val : ∀ r, r < p - 1 →
          QPhase.EqQ (term (r + 1) x)
            (QPhase.mkFrac ((a0 * (binom b0 (r + 1) * binom c0 (p - (r + 1))) : Nat) : Int) p hp.pos) := by
        intro r hr
        dsimp only [term, binomPhase, binomProd]
        have h3 : prodNat 3 (fun i => if h : i < 3 then binom (x ⟨i, h⟩).val
            ((if i = 0 then ⟨1, by have := hp.1; omega⟩
              else if i = 1 then ⟨(r + 1) % p, Nat.mod_lt _ hp.pos⟩
              else ⟨(p - (r + 1)) % p, Nat.mod_lt _ hp.pos⟩ : Fin p).val) else 1) =
            a0 * (binom b0 (r + 1) * binom c0 (p - (r + 1))) := by
          simp only [prodNat, show (0 : Nat) < 3 by omega, show (1 : Nat) < 3 by omega, show (2 : Nat) < 3 by omega, ↓reduceDIte, ↓reduceIte]
          have h10 : ¬((1 : Nat) = 0) := by omega
          have h20 : ¬((2 : Nat) = 0) := by omega
          have h21 : ¬((2 : Nat) = 1) := by omega
          simp only [h10, h20, h21, ↓reduceIte]
          rw [Nat.mod_eq_of_lt (show r + 1 < p by omega),
              Nat.mod_eq_of_lt (show p - (r + 1) < p by omega),
              Nat.one_mul, binom_one, Nat.mul_assoc]
        unfold QPhase.EqQ
        change ((prodNat 3 _ : Nat) : Int) * (p : Int) =
               ((a0 * (binom b0 (r + 1) * binom c0 (p - (r + 1))) : Nat) : Int) * ((p ^ 1 : Nat) : Int)
        rw [h3, Nat.pow_one]
      have hsum_num : ∀ m, m ≤ p - 1 →
          QPhase.EqMod1
            (QPhase.sumQ m (fun r => term (r + 1) x))
            (QPhase.mkFrac ((sumNat m (fun r => a0 * (binom b0 (r + 1) * binom c0 (p - (r + 1)))) : Nat) : Int) p hp.pos) := by
        intro m; induction m with
        | zero =>
          intro _; simp only [QPhase.sumQ, sumNat]
          exact QPhase.eqMod1_of_eqQ (by change 0 * (p : Int) = 0 * (1 : Int); simp)
        | succ k ihk =>
          intro hk
          simp only [QPhase.sumQ, sumNat]
          refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (ihk (by omega)) (QPhase.eqMod1_of_eqQ (hterm_val k (by omega)))) ?_
          apply QPhase.eqMod1_of_eqQ; unfold QPhase.EqQ
          generalize sumNat k (fun r => a0 * (binom b0 (r + 1) * binom c0 (p - (r + 1)))) = A
          generalize a0 * (binom b0 (k + 1) * binom c0 (p - (k + 1))) = B
          change ((A : Int) * (p : Int) + (B : Int) * (p : Int)) * (p : Int) =
                 (((A + B : Nat) : Int)) * ((p * p : Nat) : Int)
          simp only [Int.natCast_add, Int.natCast_mul]; grind
      refine QPhase.eqMod1_trans ?_ (QPhase.eqMod1_symm (hsum_num (p - 1) (Nat.le_refl _)))
      have hvand := binom_vandermonde b0 c0 p
      have hmid : sumNat (p + 1) (fun j => binom b0 j * binom c0 (p - j)) =
          sumNat (p - 1) (fun r => binom b0 (r + 1) * binom c0 (p - (r + 1))) := by
        have hp_eq : p = (p - 1) + 1 := by have := hp.1; omega
        have hstep1 : sumNat (p + 1) (fun j => binom b0 j * binom c0 (p - j)) =
            sumNat p (fun j => binom b0 j * binom c0 (p - j)) + binom b0 p * binom c0 (p - p) := rfl
        rw [hstep1, binom_gt (x ⟨1, by omega⟩).isLt, Nat.zero_mul, Nat.add_zero]
        have hsh : sumNat p (fun j => binom b0 j * binom c0 (p - j)) =
            binom b0 0 * binom c0 (p - 0) + sumNat (p - 1) (fun r => binom b0 (r + 1) * binom c0 (p - (r + 1))) := by
          have h1 := sumNat_succ_shift (p - 1) (fun j => binom b0 j * binom c0 (p - j))
          rwa [← hp_eq] at h1
        rw [hsh, Nat.sub_zero, binom_gt (x ⟨2, by omega⟩).isLt, Nat.mul_zero, Nat.zero_add]
      rw [hmid] at hvand
      have hsum_eq : sumNat (p - 1) (fun r => a0 * (binom b0 (r + 1) * binom c0 (p - (r + 1)))) =
          a0 * binom (b0 + c0) p := by
        rw [sumNat_mul_left, ← hvand]
      rw [hsum_eq]
      have hmc := modCarry_congr_binom hp b0 c0 (x ⟨1, by omega⟩).isLt (x ⟨2, by omega⟩).isLt
      have hmod_eq : (a0 * modCarry p b0 c0) % p = (a0 * binom (b0 + c0) p) % p := by
        rw [Nat.mul_mod, hmc, ← Nat.mul_mod]
      let A := a0 * modCarry p b0 c0
      let B := a0 * binom (b0 + c0) p
      have h1 := Nat.div_add_mod A p
      have h2 := Nat.div_add_mod B p
      have hA : ((p * (A / p) + A % p : Nat) : Int) = (A : Int) := congrArg Nat.cast h1
      have hB : ((p * (B / p) + B % p : Nat) : Int) = (B : Int) := congrArg Nat.cast h2
      simp only [Int.natCast_add, Int.natCast_mul] at hA hB
      have hm : ((A % p : Nat) : Int) = ((B % p : Nat) : Int) := congrArg Nat.cast hmod_eq
      refine ⟨((A / p : Nat) : Int) - ((B / p : Nat) : Int), ?_⟩
      change ((A : Int) * (p : Int) - (B : Int) * (p : Int)) =
             (((A / p : Nat) : Int) - ((B / p : Nat) : Int)) * ((p : Int) * (p : Int))
      grind
    have hterm_lvl : ∀ r, r < p - 1 → InDiagClifford p 3 hp.pos (p + 1) (term (r + 1)) := by
      intro r hr
      let a : Vec p 3 := fun i =>
        if i.val = 0 then ⟨1, by have := hp.1; omega⟩
        else if i.val = 1 then ⟨(r + 1) % p, Nat.mod_lt _ hp.pos⟩
        else ⟨(p - (r + 1)) % p, Nat.mod_lt _ hp.pos⟩
      have hdeg : multiDeg a = p + 1 := by
        unfold multiDeg
        simp only [sumNat, show (0 : Nat) < 3 by omega, show (1 : Nat) < 3 by omega, show (2 : Nat) < 3 by omega, ↓reduceDIte]
        have h0 : (a ⟨0, by omega⟩).val = 1 := rfl
        have h1 : (a ⟨1, by omega⟩).val = (r + 1) % p := rfl
        have h2 : (a ⟨2, by omega⟩).val = (p - (r + 1)) % p := rfl
        rw [h0, h1, h2, Nat.mod_eq_of_lt (show r + 1 < p by omega), Nat.mod_eq_of_lt (show p - (r + 1) < p by omega)]
        omega
      exact inDiagClifford_binomPhase hp (p + 1) 1 a (Nat.le_refl 1) (by rw [hdeg]; omega)
    have hsum_lvl : InDiagClifford p 3 hp.pos (p + 1) (fun x => QPhase.sumQ (p - 1) (fun r => term (r + 1) x)) :=
      inDiagClifford_sumQ hterm_lvl
    exact inDiagClifford_congr (fun x => QPhase.eqMod1_symm (hcongr_sum x)) hsum_lvl
  · -- PART 2 (Lower Bound): `Δ_{e_1}^{p-1} (Δ_{e_2} (Δ_{e_0} φ_{ω_I})) (0) ≡ 1/p ≢ 0 (mod 1)`!
    intro hmem
    let e0 : Vec p 3 := vecBasis hp.pos ⟨0, by omega⟩
    let e1 : Vec p 3 := vecBasis hp.pos ⟨1, by omega⟩
    let e2 : Vec p 3 := vecBasis hp.pos ⟨2, by omega⟩
    let h2 := delta hp.pos e2 (delta hp.pos e0 (tqdTypeIPhase hp.pos))
    -- Since `φ ∈ 𝒞_d^{(p)}`, `h2 = Δ_{e_2} Δ_{e_0} φ ∈ 𝒞_d^{(p - 2)}`, so `iterDelta e1 (p - 1) h2 0 ≡ 0`!
    have hh2_lvl : InDiagClifford p 3 hp.pos (p - 2) h2 := by
      have hmem' : InDiagClifford p 3 hp.pos ((p - 2) + 1 + 1) (tqdTypeIPhase hp.pos) :=
        inDiagClifford_mono_le (by have := hp.1; omega) hmem
      exact (hmem' e0) e2
    have hzero : QPhase.EqMod1 (iterDelta hp.pos e1 (p - 1) h2 (vecZero p 3 hp.pos)) 0 :=
      iterDelta_zero_of_gt e1 (by have := hp.1; omega) hh2_lvl (vecZero p 3 hp.pos)
    -- Step A: `delta e0 φ (a, b, c) ≡ C_p(b, c) / p (mod 1)`!
    have hstepA : ∀ x : Vec p 3,
        QPhase.EqMod1 (delta hp.pos e0 (tqdTypeIPhase hp.pos) x)
          (QPhase.mkFrac (modCarry p (x ⟨1, by omega⟩).val (x ⟨2, by omega⟩).val : Int) p hp.pos) := by
      intro x; unfold delta tqdTypeIPhase
      have hx0 : (vecAdd hp.pos x e0 ⟨0, by omega⟩).val = ((x ⟨0, by omega⟩).val + 1) % p := by
        simp [vecAdd, e0, vecBasis, Nat.mod_eq_of_lt (show 1 < p by have := hp.1; omega)]
      have hx1 : vecAdd hp.pos x e0 ⟨1, by omega⟩ = x ⟨1, by omega⟩ := by
        apply Fin.ext
        have hne : (⟨1, by omega⟩ : Fin 3) ≠ ⟨0, by omega⟩ := fun h => by
          have := congrArg Fin.val h; simp at this
        simp only [vecAdd, e0, vecBasis, hne, ↓reduceIte, Nat.add_zero, Nat.mod_eq_of_lt (x ⟨1, by omega⟩).isLt]
      have hx2 : vecAdd hp.pos x e0 ⟨2, by omega⟩ = x ⟨2, by omega⟩ := by
        apply Fin.ext
        have hne : (⟨2, by omega⟩ : Fin 3) ≠ ⟨0, by omega⟩ := fun h => by
          have := congrArg Fin.val h; simp at this
        simp only [vecAdd, e0, vecBasis, hne, ↓reduceIte, Nat.add_zero, Nat.mod_eq_of_lt (x ⟨2, by omega⟩).isLt]
      rw [hx0, hx1, hx2]
      let a0 := (x ⟨0, by omega⟩).val
      let C := modCarry p (x ⟨1, by omega⟩).val (x ⟨2, by omega⟩).val
      have hwrap : (((a0 + 1) % p : Nat) : Int) + (((a0 + 1) / p : Nat) : Int) * (p : Int) = (a0 : Int) + 1 := by
        have hd := Nat.div_add_mod (a0 + 1) p
        have hc : ((p * ((a0 + 1) / p) + (a0 + 1) % p : Nat) : Int) = ((a0 + 1 : Nat) : Int) := congrArg Nat.cast hd
        simp only [Int.natCast_add, Int.natCast_mul] at hc; grind
      refine ⟨-(((a0 + 1) / p : Nat) : Int) * (C : Int), ?_⟩
      change ((((a0 + 1) % p * C : Nat) : Int) * (p : Int) + (-((a0 * C : Nat) : Int)) * (p : Int)) * (p : Int) -
             (C : Int) * ((p * p : Nat) : Int) =
             (-(((a0 + 1) / p : Nat) : Int) * (C : Int)) * (((p * p : Nat) : Int) * (p : Int))
      simp only [Int.natCast_mul]; grind
    -- Step B: `h2 (0, b, 0) ≡ (if b = p - 1 then 1/p else 0)`!
    let g1 : Vec p 3 → QPhase := fun x =>
      QPhase.mkFrac (modCarry p (x ⟨1, by omega⟩).val (x ⟨2, by omega⟩).val : Int) p hp.pos
    have hh2_val : ∀ b : Fin p,
        QPhase.EqMod1 (h2 (fun i => if i.val = 1 then b else ⟨0, hp.pos⟩))
          (if b.val = p - 1 then QPhase.mkFrac 1 p hp.pos else 0) := by
      intro b
      let xb : Vec p 3 := fun i => if i.val = 1 then b else ⟨0, hp.pos⟩
      have h1 : QPhase.EqMod1 (h2 xb) (delta hp.pos e2 g1 xb) :=
        QPhase.eqMod1_sub_congr (hstepA _) (hstepA _)
      refine QPhase.eqMod1_trans h1 ?_
      have hxb1 : (vecAdd hp.pos xb e2 ⟨1, by omega⟩).val = b.val := by
        simp [vecAdd, xb, e2, vecBasis, Nat.mod_eq_of_lt b.isLt]
      have hxb2 : (vecAdd hp.pos xb e2 ⟨2, by omega⟩).val = 1 := by
        simp [vecAdd, xb, e2, vecBasis, Nat.mod_eq_of_lt (show 1 < p by have := hp.1; omega)]
      have hxb1' : (xb ⟨1, by omega⟩).val = b.val := rfl
      have hxb2' : (xb ⟨2, by omega⟩).val = 0 := rfl
      unfold delta g1
      rw [hxb1, hxb2, hxb1', hxb2']
      have hc0 : modCarry p b.val 0 = 0 := Nat.div_eq_of_lt (by have := b.isLt; omega)
      rw [hc0]
      by_cases hb : b.val = p - 1
      · simp only [hb, ↓reduceIte]
        have hc1 : modCarry p (p - 1) 1 = 1 := by
          unfold modCarry; have : p - 1 + 1 = p := by have := hp.1; omega
          rw [this, Nat.div_self hp.pos]
        rw [hc1]; apply QPhase.eqMod1_of_eqQ; unfold QPhase.EqQ
        change ((1 : Int) * (p : Int) + (-0) * (p : Int)) * (p : Int) = (1 : Int) * ((p * p : Nat) : Int)
        simp only [Int.natCast_mul]; grind
      · simp only [hb, ↓reduceIte]
        have hc1 : modCarry p b.val 1 = 0 := by
          unfold modCarry; apply Nat.div_eq_of_lt; have := b.isLt; omega
        rw [hc1]; apply QPhase.eqMod1_of_eqQ; unfold QPhase.EqQ
        change ((0 : Int) * (p : Int) + (-0) * (p : Int)) * 1 = 0 * ((p * p : Nat) : Int); simp
    -- Step C: Induction on `k ≤ p - 1` directly on `iterDelta hp.pos e1 k h2`!
    have hiter_e1 : ∀ (k : Nat) (b : Fin p), b.val + k ≤ p - 1 →
        QPhase.EqMod1
          (iterDelta hp.pos e1 k h2 (fun i => if i.val = 1 then b else ⟨0, hp.pos⟩))
          (if b.val + k = p - 1 then QPhase.mkFrac 1 p hp.pos else 0) := by
      intro k; induction k with
      | zero =>
        intro b _; simp only [iterDelta, Nat.add_zero]; exact hh2_val b
      | succ m ihm =>
        intro b hbm
        change QPhase.EqMod1 (delta hp.pos e1 (iterDelta hp.pos e1 m h2) (fun i => if i.val = 1 then b else ⟨0, hp.pos⟩)) _
        unfold delta
        have hbp1 : b.val + 1 < p := by have := hp.1; omega
        let b' : Fin p := ⟨b.val + 1, hbp1⟩
        have hadd_b : vecAdd hp.pos (fun i => if i.val = 1 then b else ⟨0, hp.pos⟩) e1 =
            (fun i => if i.val = 1 then b' else ⟨0, hp.pos⟩) := by
          funext i; apply Fin.ext
          by_cases hi : i.val = 1
          · have hfin : i = ⟨1, by omega⟩ := Fin.ext hi
            rw [hfin]
            simp [vecAdd, e1, vecBasis, b', Nat.mod_eq_of_lt (show 1 < p by have := hp.1; omega),
                  Nat.mod_eq_of_lt hbp1]
          · have hne : i ≠ ⟨1, by omega⟩ := fun h => hi (congrArg Fin.val h)
            simp only [vecAdd, e1, vecBasis, hi, hne, ↓reduceIte, Nat.add_zero, Nat.zero_mod]
        rw [hadd_b]
        have h1 := ihm b' (show b'.val + m ≤ p - 1 by dsimp only [b']; omega)
        have h2' := ihm b (by omega)
        have hlt_b : b.val + m ≠ p - 1 := by omega
        simp only [hlt_b, ↓reduceIte] at h2'
        refine QPhase.eqMod1_trans (QPhase.eqMod1_sub_congr h1 h2') ?_
        have hb'_eq : b'.val + m = b.val + (m + 1) := by dsimp only [b']; omega
        rw [hb'_eq]
        have hneg0 : QPhase.EqMod1 (-(0 : QPhase)) 0 := QPhase.eqMod1_of_eqQ (by unfold QPhase.EqQ; change (-0 : Int) * 1 = 0 * 1; simp)
        exact QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (QPhase.eqMod1_refl _) hneg0) (QPhase.eqMod1_add_zero _)
    have hzero_vec : (fun i : Fin 3 => if i.val = 1 then (⟨0, hp.pos⟩ : Fin p) else ⟨0, hp.pos⟩) = vecZero p 3 hp.pos := by
      funext i; by_cases hi : i.val = 1 <;> simp [hi, vecZero]
    have hval := hiter_e1 (p - 1) ⟨0, hp.pos⟩ (show (0 : Nat) + (p - 1) ≤ p - 1 by omega)
    rw [hzero_vec] at hval
    have hcond : (⟨0, hp.pos⟩ : Fin p).val + (p - 1) = p - 1 := by simp
    simp only [hcond, ↓reduceIte] at hval
    have h1p0 : QPhase.EqMod1 (QPhase.mkFrac 1 p hp.pos) 0 :=
      QPhase.eqMod1_trans (QPhase.eqMod1_symm hval) hzero
    rw [QPhase.eqMod1_zero_iff] at h1p0
    obtain ⟨z, hz⟩ := h1p0
    change (1 : Int) = z * (p : Int) at hz
    have hp2 := hp.1
    by_cases hzp : z ≥ 1
    · have : z * (p : Int) ≥ 1 * (p : Int) := Int.mul_le_mul_of_nonneg_right hzp (by omega)
      omega
    · by_cases hzn : z ≤ -1
      · have : z * (p : Int) ≤ (-1) * (p : Int) := Int.mul_le_mul_of_nonneg_right hzn (by omega)
        omega
      · have hz0 : z = 0 := by omega
        rw [hz0] at hz; simp at hz

/-! ## 3. Theorem 5a & 5b: Exponent-`p` Collapse & On-Site Phase Stripping -/

/-- Helper: `zsmul c 0 ≡ 0 (mod 1)`. -/
theorem eqMod1_zsmul_zero_aux (c : Int) : QPhase.EqMod1 (QPhase.zsmul c 0) 0 :=
  QPhase.eqMod1_of_eqQ (by unfold QPhase.zsmul QPhase.EqQ; change (c * 0) * (1 : Int) = 0 * (1 : Int); simp)

/-- For any `f ∈ 𝒞_d^{(k), N}` with `k ≤ p - 2` and prime `p`, the `p`-fold orbit sum
`N_v f(x) := ∑_{r=0}^{p-1} f(x + r v)` is identically `0 (mod 1)` whenever `f(0) ≡ 0 (mod 1)`! -/
theorem orbit_sum_zero_of_le_sub_two {p N k : Nat} (hp : IsPrime p) (hk : k + 2 ≤ p)
    (v : Vec p N) (f : Vec p N → QPhase) (hf : InDiagClifford p N hp.pos k f)
    (hf0 : QPhase.EqMod1 (f (vecZero p N hp.pos)) 0) (x : Vec p N) :
    QPhase.EqMod1 (orbitSum hp.pos v f x) 0 := by
  let g : Vec p 1 → QPhase := fun u => f (vecAdd hp.pos x (vecScale hp.pos (u ⟨0, by omega⟩).val v))
  have hg_lvl : InDiagClifford p 1 hp.pos k g := by
    have hpull : ∀ (L : Nat) (h : Vec p N → QPhase),
        InDiagClifford p N hp.pos L h →
        ∀ x0 : Vec p N, InDiagClifford p 1 hp.pos L (fun u => h (vecAdd hp.pos x0 (vecScale hp.pos (u ⟨0, by omega⟩).val v))) := by
      intro L; induction L with
      | zero => intro h hh x0 u1 u2; exact hh _ _
      | succ m ihm =>
        intro h hh x0 s
        let sv := vecScale hp.pos (s ⟨0, by omega⟩).val v
        have hstep : ∀ u : Vec p 1,
            delta hp.pos s (fun w => h (vecAdd hp.pos x0 (vecScale hp.pos (w ⟨0, by omega⟩).val v))) u =
            delta hp.pos sv h (vecAdd hp.pos x0 (vecScale hp.pos (u ⟨0, by omega⟩).val v)) := by
          intro u; dsimp only [delta]
          have harg : vecAdd hp.pos x0 (vecScale hp.pos ((vecAdd hp.pos u s) ⟨0, by omega⟩).val v) =
                      vecAdd hp.pos (vecAdd hp.pos x0 (vecScale hp.pos (u ⟨0, by omega⟩).val v)) sv := by
            funext i; apply Fin.ext; simp only [vecAdd, vecScale, sv]
            have hL : ((x0 i).val + (((u ⟨0, by omega⟩).val + (s ⟨0, by omega⟩).val) % p * (v i).val) % p) % p =
                      ((x0 i).val + (u ⟨0, by omega⟩).val * (v i).val + (s ⟨0, by omega⟩).val * (v i).val) % p := by
              rw [Nat.add_mod_mod, Nat.add_mod (x0 i).val, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod,
                  Nat.add_mul, ← Nat.add_assoc]
            have hR : (((x0 i).val + ((u ⟨0, by omega⟩).val * (v i).val) % p) % p + ((s ⟨0, by omega⟩).val * (v i).val) % p) % p =
                      ((x0 i).val + (u ⟨0, by omega⟩).val * (v i).val + (s ⟨0, by omega⟩).val * (v i).val) % p := by
              rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc, ← Nat.add_mod_mod (x0 i).val,
                  Nat.mod_add_mod, Nat.add_mod_mod, ← Nat.add_assoc]
            rw [hL, hR]
          rw [harg]
        exact inDiagClifford_congr (fun u => by rw [hstep u]; exact QPhase.eqMod1_refl _) (ihm (delta hp.pos sv h) (hh sv) x0)
    exact hpull k f hf x
  -- `p · f` is constant (`𝒞_d^{(0)}`), so `p · f(y) ≡ p · f(0) ≡ 0 (mod 1)`!
  have hpf0 : ∀ y : Vec p N, QPhase.EqMod1 (QPhase.nsmul p (f y)) 0 := by
    intro y
    have hf_up : InDiagClifford p N hp.pos (p - 1) f := inDiagClifford_mono_le (by omega) hf
    have hdrop := p_mul_level_drop hp (Nat.le_refl (p - 1)) hf_up
    rw [Nat.sub_self] at hdrop
    exact QPhase.eqMod1_trans (hdrop y (vecZero p N hp.pos))
      (QPhase.eqMod1_trans (QPhase.eqMod1_zsmul_congr (p : Int) hf0) (eqMod1_zsmul_zero_aux (p : Int)))
  have horb_eq : QPhase.EqMod1 (orbitSum hp.pos v f x) (QPhase.sumList (allVecs p 1) g) := by
    unfold orbitSum
    have hfin := eqMod1_sumQ_eq_sumList_finRange p (fun r : Fin p => f (vecAdd hp.pos x (vecScale hp.pos r.val v)))
    refine QPhase.eqMod1_trans ?_ (QPhase.eqMod1_trans hfin ?_)
    · apply QPhase.eqMod1_sumQ_congr; intro r hr; simp only [hr, ↓reduceDIte]; exact QPhase.eqMod1_refl _
    · apply eqMod1_sumList_bijection (List.finRange p) (allVecs p 1) (List.nodup_finRange p) (nodup_allVecs p 1)
        (fun r _ => r) (fun u => u ⟨0, by omega⟩)
      · intro r _; exact mem_allVecs _
      · intro u _; exact List.mem_finRange _
      · intro r _; rfl
      · intro u _; funext i; have : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega); rw [this]
      · intro r _; exact QPhase.eqMod1_refl _
  refine QPhase.eqMod1_trans horb_eq ?_
  have hne : ∀ u ∈ allVecs p 1,
      QPhase.EqMod1 (g u)
        (QPhase.sumList (allVecs p 1) (fun a => QPhase.nsmul (binomProd u a) (multiDelta hp.pos a g (vecZero p 1 hp.pos)))) :=
    fun u _ => newton_expansion hp.pos g u
  refine QPhase.eqMod1_trans (QPhase.eqMod1_sumList_congr hne) ?_
  refine QPhase.eqMod1_trans (QPhase.eqMod1_sumList_comm (allVecs p 1) (allVecs p 1) _) ?_
  have hterm0 : ∀ a ∈ allVecs p 1,
      QPhase.EqMod1
        (QPhase.sumList (allVecs p 1) (fun u => QPhase.nsmul (binomProd u a) (multiDelta hp.pos a g (vecZero p 1 hp.pos))))
        0 := by
    intro a _
    by_cases hgt : k < multiDeg a
    · have hnc0 : QPhase.EqMod1 (multiDelta hp.pos a g (vecZero p 1 hp.pos)) 0 :=
        multiDelta_zero_of_gt a hgt hg_lvl (vecZero p 1 hp.pos)
      have hz : ∀ u ∈ allVecs p 1, QPhase.EqMod1 (QPhase.nsmul (binomProd u a) (multiDelta hp.pos a g (vecZero p 1 hp.pos))) 0 := by
        intro u _
        exact QPhase.eqMod1_trans (QPhase.eqMod1_zsmul_congr _ hnc0) (eqMod1_zsmul_zero_aux _)
      exact QPhase.eqMod1_trans (QPhase.eqMod1_sumList_congr hz) (QPhase.eqMod1_sumList_zero _)
    · let a0 := (a ⟨0, by omega⟩).val
      have ha0_eq : multiDeg a = a0 := by unfold multiDeg; simp [sumNat, a0]
      have ha0_le : a0 + 2 ≤ p := by omega
      have hpull_nsmul : QPhase.EqMod1
          (QPhase.sumList (allVecs p 1) (fun u => QPhase.nsmul (binomProd u a) (multiDelta hp.pos a g (vecZero p 1 hp.pos))))
          (QPhase.nsmul (binom p (a0 + 1)) (multiDelta hp.pos a g (vecZero p 1 hp.pos))) := by
        have hbij := eqMod1_sumList_bijection (allVecs p 1) (List.finRange p) (nodup_allVecs p 1) (List.nodup_finRange p)
          (fun u => u ⟨0, by omega⟩) (fun r _ => r)
          (fun u _ => List.mem_finRange _) (fun r _ => mem_allVecs _)
          (fun u _ => by funext i; have : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega); rw [this])
          (fun r _ => rfl)
          (fun u => QPhase.nsmul (binomProd u a) (multiDelta hp.pos a g (vecZero p 1 hp.pos)))
          (fun r => QPhase.nsmul (binom r.val a0) (multiDelta hp.pos a g (vecZero p 1 hp.pos)))
          (fun u _ => by
            have hvb : binomProd u a = binom (u ⟨0, by omega⟩).val a0 := by
              unfold binomProd; simp [prodNat, a0]
            rw [hvb]; exact QPhase.eqMod1_refl _)
        refine QPhase.eqMod1_trans hbij ?_
        have hq := eqMod1_sumQ_eq_sumList_finRange p (fun r : Fin p => QPhase.nsmul (binom r.val a0) (multiDelta hp.pos a g (vecZero p 1 hp.pos)))
        refine QPhase.eqMod1_trans (QPhase.eqMod1_symm hq) ?_
        have hsum_ns : ∀ m, m ≤ p →
            QPhase.EqMod1
              (QPhase.sumQ m (fun r => if h : r < p then QPhase.nsmul (binom r a0) (multiDelta hp.pos a g (vecZero p 1 hp.pos)) else 0))
              (QPhase.nsmul (sumNat m (fun r => binom r a0)) (multiDelta hp.pos a g (vecZero p 1 hp.pos))) := by
          intro m; induction m with
          | zero => intro _; exact QPhase.eqMod1_symm (QPhase.eqMod1_zero_zsmul _)
          | succ t iht =>
            intro ht
            simp only [QPhase.sumQ, show t < p by omega, ↓reduceDIte, sumNat]
            refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (iht (by omega)) (QPhase.eqMod1_refl _)) ?_
            simp only [QPhase.nsmul, Int.natCast_add]
            exact QPhase.eqMod1_symm (QPhase.eqMod1_add_zsmul _ _ _)
        have hfull := hsum_ns p (Nat.le_refl p)
        rwa [sumNat_binom_hockey p a0] at hfull
      refine QPhase.eqMod1_trans hpull_nsmul ?_
      obtain ⟨q, hq⟩ := hp.dvd_binom (k := a0 + 1) (by omega) (by omega)
      have hp_nc0 : QPhase.EqMod1 (QPhase.nsmul p (multiDelta hp.pos a g (vecZero p 1 hp.pos))) 0 := by
        have hcomm := multiDeltaFrom_nsmul hp.pos p a 0 g (vecZero p 1 hp.pos)
        refine QPhase.eqMod1_trans (QPhase.eqMod1_symm hcomm) ?_
        -- `fun y => p * g y ≡ 0`, so `multiDeltaFrom a 0 (p * g) 0 ≡ 0`!
        have hmd0 : ∀ (d j : Nat), 1 - j = d → ∀ (h : Vec p 1 → QPhase), (∀ u, QPhase.EqMod1 (h u) 0) →
            ∀ u, QPhase.EqMod1 (multiDeltaFrom hp.pos a j h u) 0 := by
          intro d; induction d with
          | zero =>
            intro j hj h hh u; unfold multiDeltaFrom; simp only [show ¬(j < 1) by omega, ↓reduceDIte]; exact hh u
          | succ m ihm =>
            intro j hj h hh u; have hj1 : j < 1 := by omega
            unfold multiDeltaFrom; simp only [hj1, ↓reduceDIte]
            have hiter0 : ∀ r z, QPhase.EqMod1 (iterDelta hp.pos (vecBasis hp.pos ⟨j, hj1⟩) r (multiDeltaFrom hp.pos a (j + 1) h) z) 0 := by
              intro r; induction r with
              | zero => exact ihm (j + 1) (by omega) h hh
              | succ t iht =>
                intro z; dsimp only [iterDelta, delta]
                rw [QPhase.eqMod1_sub_zero_iff]; exact QPhase.eqMod1_trans (iht _) (QPhase.eqMod1_symm (iht _))
            exact hiter0 _ u
        exact hmd0 1 0 (by omega) (fun u => QPhase.nsmul p (g u)) (fun u => hpf0 _) (vecZero p 1 hp.pos)
      rw [hq]
      have hassoc : QPhase.EqMod1 (QPhase.nsmul (p * q) (multiDelta hp.pos a g (vecZero p 1 hp.pos)))
          (QPhase.nsmul q (QPhase.nsmul p (multiDelta hp.pos a g (vecZero p 1 hp.pos)))) := by
        apply QPhase.eqMod1_of_eqQ
        unfold QPhase.nsmul QPhase.zsmul QPhase.EqQ
        simp only [Int.natCast_mul]; grind
      exact QPhase.eqMod1_trans hassoc (QPhase.eqMod1_trans (QPhase.eqMod1_zsmul_congr _ hp_nc0) (eqMod1_zsmul_zero_aux _))
  exact QPhase.eqMod1_trans (QPhase.eqMod1_sumList_congr hterm0) (QPhase.eqMod1_sumList_zero _)

/-- General `X𝒞_d^{(k)}` operator `h = χ(α) X(v) D[f]` acting on states `ψ : Vec p N → K` by
`(h ψ)(y) = χ(α + f(y - v)) · ψ(y - v)`. -/
def xcOpAct {K : Type} (R : PhaseRing K) {p N : Nat} (hp : p > 0)
    (α : QPhase) (v : Vec p N) (f : Vec p N → QPhase) (ψ : Vec p N → K) (y : Vec p N) : K :=
  R.mul (R.chi (α + f (vecSub hp y v))) (ψ (vecSub hp y v))

/-- Iterated action `h^t ψ` of an `X𝒞_d^{(k)}` operator. -/
def xcOpPow {K : Type} (R : PhaseRing K) {p N : Nat} (hp : p > 0)
    (α : QPhase) (v : Vec p N) (f : Vec p N → QPhase) : Nat → (Vec p N → K) → (Vec p N → K)
  | 0, ψ => ψ
  | t + 1, ψ => xcOpAct R hp α v f (xcOpPow R hp α v f t ψ)

/-- Closed-form action of `h^t` for every `t : Nat`. -/
theorem xcOpPow_formula {K : Type} (R : PhaseRing K) {p N : Nat} (hp : p > 0)
    (α : QPhase) (v : Vec p N) (f : Vec p N → QPhase) (t : Nat) (ψ : Vec p N → K) (y : Vec p N) :
    xcOpPow R hp α v f t ψ y =
    R.mul (R.chi (QPhase.nsmul t α + QPhase.sumQ t (fun r => f (vecSub hp y (vecScale hp (r + 1) v)))))
          (ψ (vecSub hp y (vecScale hp t v))) := by
  induction t generalizing y with
  | zero =>
    simp only [xcOpPow, QPhase.nsmul, QPhase.sumQ]
    have h0 : QPhase.EqMod1 (QPhase.zsmul ((0 : Nat) : Int) α + 0) 0 := by
      refine QPhase.eqMod1_trans (QPhase.eqMod1_add_zero _) ?_
      apply QPhase.eqMod1_of_eqQ; unfold QPhase.zsmul QPhase.EqQ
      change ((0 : Int) * α.num) * (1 : Int) = 0 * (α.den : Int); simp
    have hvs0 : vecSub hp y (vecScale hp 0 v) = y := by
      funext i; apply Fin.ext; simp [vecSub, vecScale, Nat.mod_eq_of_lt (y i).isLt]
    rw [R.chi_congr _ _ h0, R.chi_zero, R.one_mul, hvs0]
  | succ m ihm =>
    simp only [xcOpPow, xcOpAct]
    rw [ihm (vecSub hp y v), ← R.mul_assoc, ← R.chi_add]
    have hsub_step : ∀ r : Nat,
        vecSub hp (vecSub hp y v) (vecScale hp r v) = vecSub hp y (vecScale hp (r + 1) v) := by
      intro r; funext i; apply Fin.ext; simp only [vecSub, vecScale]
      have hy := (y i).isLt; have hv := (v i).isLt
      apply mod_add_cancel (S := ((r + 1) * (v i).val) % p) hp (Nat.mod_lt _ hp) (Nat.mod_lt _ hp)
      rw [Nat.add_mod_mod, Nat.add_mod_mod]
      have hlt := Nat.mod_lt ((r + 1) * (v i).val) hp
      have hR : (((r + 1) * (v i).val) % p + ((y i).val + p - ((r + 1) * (v i).val) % p)) % p = (y i).val := by
        have : ((r + 1) * (v i).val) % p + ((y i).val + p - ((r + 1) * (v i).val) % p) = (y i).val + p := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
      rw [hR]
      have hL1 : (((r + 1) * (v i).val) % p + (((y i).val + p - (v i).val) % p + p - (r * (v i).val) % p)) % p =
                 ((r * (v i).val) % p + (v i).val + (((y i).val + p - (v i).val) % p + p - (r * (v i).val) % p)) % p := by
        rw [Nat.mod_add_mod, Nat.add_mul, Nat.one_mul, Nat.add_mod (r * (v i).val + (v i).val),
            Nat.add_mod (r * (v i).val), Nat.add_mod ((r * (v i).val) % p + (v i).val),
            Nat.add_mod ((r * (v i).val) % p)]
        simp
      rw [hL1]
      have hltr := Nat.mod_lt (r * (v i).val) hp
      have hL2 : (r * (v i).val) % p + (v i).val + (((y i).val + p - (v i).val) % p + p - (r * (v i).val) % p) =
                 ((v i).val + ((y i).val + p - (v i).val) % p) + p := by omega
      rw [hL2, Nat.add_mod_right, Nat.add_mod_mod]
      have hL3 : (v i).val + ((y i).val + p - (v i).val) = (y i).val + p := by omega
      rw [hL3, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
    rw [hsub_step m]
    congr 1; apply R.chi_congr
    have hshift_sum : ∀ (L : Nat) (F : Nat → QPhase),
        QPhase.EqMod1 (F 0 + QPhase.sumQ L (fun r => F (r + 1))) (QPhase.sumQ (L + 1) F) := by
      intro L F; induction L with
      | zero =>
        simp only [QPhase.sumQ]
        exact QPhase.eqMod1_trans (QPhase.eqMod1_add_zero _) (QPhase.eqMod1_symm (QPhase.eqMod1_zero_add _))
      | succ k ihk =>
        simp only [QPhase.sumQ]
        exact QPhase.eqMod1_trans (QPhase.eqMod1_symm (QPhase.eqMod1_add_assoc _ _ _))
          (QPhase.eqMod1_add_congr ihk (QPhase.eqMod1_refl _))
    have hsum_congr : QPhase.EqMod1
        (QPhase.sumQ m (fun r => f (vecSub hp (vecSub hp y v) (vecScale hp (r + 1) v))))
        (QPhase.sumQ m (fun r => f (vecSub hp y (vecScale hp (r + 1 + 1) v)))) := by
      apply QPhase.eqMod1_sumQ_congr; intro r _
      rw [hsub_step (r + 1)]; exact QPhase.eqMod1_refl _
    have hfv : vecSub hp y v = vecSub hp y (vecScale hp 1 v) := by
      funext i; apply Fin.ext; simp [vecSub, vecScale, Nat.one_mul, Nat.mod_eq_of_lt (v i).isLt]
    have hreord : ∀ A B C D : QPhase, QPhase.EqMod1 ((A + B) + (C + D)) ((C + A) + (B + D)) := by
      intro A B C D; apply QPhase.eqMod1_of_eqQ; unfold QPhase.EqQ
      change (((A.num * (B.den : Int) + B.num * (A.den : Int)) * ((C.den * D.den : Nat) : Int) +
               (C.num * (D.den : Int) + D.num * (C.den : Int)) * ((A.den * B.den : Nat) : Int)) *
              (((C.den * A.den) * (B.den * D.den) : Nat) : Int)) =
             (((C.num * (A.den : Int) + A.num * (C.den : Int)) * ((B.den * D.den : Nat) : Int) +
               (B.num * (D.den : Int) + D.num * (B.den : Int)) * ((C.den * A.den : Nat) : Int)) *
              (((A.den * B.den) * (C.den * D.den) : Nat) : Int))
      simp only [Int.natCast_mul]; grind
    refine QPhase.eqMod1_trans (hreord _ _ _ _) ?_
    apply QPhase.eqMod1_add_congr
    · have : QPhase.EqMod1 (QPhase.nsmul m α + QPhase.nsmul 1 α) (QPhase.nsmul (m + 1) α) := by
        simp only [QPhase.nsmul, Int.natCast_add]; exact QPhase.eqMod1_symm (QPhase.eqMod1_add_zsmul _ _ _)
      refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (QPhase.eqMod1_refl _) ?_) this
      apply QPhase.eqMod1_of_eqQ; unfold QPhase.nsmul QPhase.zsmul QPhase.EqQ; grind
    · have hf1 : QPhase.EqMod1 (f (vecSub hp y v)) (f (vecSub hp y (vecScale hp 1 v))) := by
        rw [hfv]; exact QPhase.eqMod1_refl _
      refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr hf1 hsum_congr) ?_
      exact hshift_sum m (fun r => f (vecSub hp y (vecScale hp (r + 1) v)))

/-- Exact `p`-th power of any `X𝒞_d^{(k)}` operator is diagonal with phase `p·α + N_v f`. -/
theorem xcOpPow_prime {K : Type} (R : PhaseRing K) {p N : Nat} (hp : IsPrime p)
    (α : QPhase) (v : Vec p N) (f : Vec p N → QPhase) (ψ : Vec p N → K) (y : Vec p N) :
    xcOpPow R hp.pos α v f p ψ y =
    R.mul (R.chi (QPhase.nsmul p α + orbitSum hp.pos v f y)) (ψ y) := by
  rw [xcOpPow_formula]
  have hvp : vecSub hp.pos y (vecScale hp.pos p v) = y := by
    funext i; apply Fin.ext
    simp [vecSub, vecScale, Nat.mul_mod_right, Nat.mod_eq_of_lt (y i).isLt]
  rw [hvp]
  congr 1; apply R.chi_congr
  apply QPhase.eqMod1_add_congr (QPhase.eqMod1_refl _)
  have hq1 := eqMod1_sumQ_eq_sumList_finRange p (fun r : Fin p => f (vecSub hp.pos y (vecScale hp.pos (r.val + 1) v)))
  have hq2 := eqMod1_sumQ_eq_sumList_finRange p (fun s : Fin p => f (vecAdd hp.pos y (vecScale hp.pos s.val v)))
  have hL : QPhase.EqMod1
      (QPhase.sumQ p (fun r => f (vecSub hp.pos y (vecScale hp.pos (r + 1) v))))
      (QPhase.sumList (List.finRange p) (fun r : Fin p => f (vecSub hp.pos y (vecScale hp.pos (r.val + 1) v)))) := by
    refine QPhase.eqMod1_trans ?_ hq1
    apply QPhase.eqMod1_sumQ_congr; intro r hr; simp only [hr, ↓reduceDIte]; exact QPhase.eqMod1_refl _
  have hR : QPhase.EqMod1
      (QPhase.sumList (List.finRange p) (fun s : Fin p => f (vecAdd hp.pos y (vecScale hp.pos s.val v))))
      (orbitSum hp.pos v f y) := by
    unfold orbitSum
    refine QPhase.eqMod1_trans (QPhase.eqMod1_symm hq2) ?_
    apply QPhase.eqMod1_sumQ_congr; intro s hs; simp only [hs, ↓reduceDIte]; exact QPhase.eqMod1_refl _
  refine QPhase.eqMod1_trans hL (QPhase.eqMod1_trans ?_ hR)
  apply eqMod1_sumList_bijection (List.finRange p) (List.finRange p) (List.nodup_finRange p) (List.nodup_finRange p)
    (fun r => ⟨p - 1 - r.val, by have := r.isLt; omega⟩)
    (fun s => ⟨p - 1 - s.val, by have := s.isLt; omega⟩)
  · intro r _; exact List.mem_finRange _
  · intro s _; exact List.mem_finRange _
  · intro r _; apply Fin.ext; dsimp only; have := r.isLt; omega
  · intro s _; apply Fin.ext; dsimp only; have := s.isLt; omega
  · intro r _
    have hvec : vecSub hp.pos y (vecScale hp.pos (r.val + 1) v) =
                vecAdd hp.pos y (vecScale hp.pos (p - 1 - r.val) v) := by
      funext i; apply Fin.ext; simp only [vecSub, vecAdd, vecScale]
      have hr := r.isLt; have hy := (y i).isLt; have hv := (v i).isLt
      apply mod_add_cancel (S := ((r.val + 1) * (v i).val) % p) hp.pos (Nat.mod_lt _ hp.pos) (Nat.mod_lt _ hp.pos)
      rw [Nat.add_mod_mod, Nat.add_mod_mod]
      have hlt := Nat.mod_lt ((r.val + 1) * (v i).val) hp.pos
      have h1 : (((r.val + 1) * (v i).val) % p + ((y i).val + p - ((r.val + 1) * (v i).val) % p)) % p = (y i).val := by
        have : ((r.val + 1) * (v i).val) % p + ((y i).val + p - ((r.val + 1) * (v i).val) % p) = (y i).val + p := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
      rw [h1]
      have h2 : (((r.val + 1) * (v i).val) % p + ((y i).val + ((p - 1 - r.val) * (v i).val) % p)) % p =
                ((y i).val + ((r.val + 1) * (v i).val + (p - 1 - r.val) * (v i).val)) % p := by
        rw [Nat.add_mod (((r.val + 1) * (v i).val) % p), Nat.mod_mod, Nat.add_mod (y i).val, Nat.mod_mod,
            ← Nat.add_mod (y i).val, ← Nat.add_mod ((r.val + 1) * (v i).val)]
        congr 1; omega
      rw [h2, ← Nat.add_mul]
      have hsum_p : (r.val + 1) + (p - 1 - r.val) = p := by omega
      rw [hsum_p, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
    rw [hvec]; exact QPhase.eqMod1_refl _

/--
**Theorem 5a (Universal Exponent-`p` Collapse)**:
For every prime `p` and every `k ≤ p - 1`, any `X𝒞_d^{(k)}` operator `h = χ(α) X(v) D[f]` satisfies:
1. `h^p = χ(p·α + (N_v f)(0)) · I` (a pure global scalar on the entire Hilbert space `K^{p^N}`), AND
2. If `h` admits a nonzero `+1` eigenstate, then `h^p = I` identically on the entire Hilbert space!
-/
theorem exponent_p_collapse {K : Type} (R : PhaseRing K) {p N k : Nat} (hp : IsPrime p)
    (hk : k ≤ p - 1) (α : QPhase) (v : Vec p N) (f : Vec p N → QPhase)
    (hf : InDiagClifford p N hp.pos k f) :
    (∀ (ψ : Vec p N → K) (y : Vec p N),
      xcOpPow R hp.pos α v f p ψ y = R.mul (R.chi (QPhase.nsmul p α + orbitSum hp.pos v f (vecZero p N hp.pos))) (ψ y)) ∧
    ((∃ (ψ : Vec p N → K) (y0 : Vec p N), ψ y0 ≠ R.zero ∧ (∀ y, xcOpAct R hp.pos α v f ψ y = ψ y)) →
      ∀ (φ : Vec p N → K) (y : Vec p N), xcOpPow R hp.pos α v f p φ y = φ y) := by
  have horb_const : ∀ y : Vec p N, QPhase.EqMod1 (orbitSum hp.pos v f y) (orbitSum hp.pos v f (vecZero p N hp.pos)) := by
    have hf_up : InDiagClifford p N hp.pos (p - 1) f := inDiagClifford_mono_le hk hf
    have hdrop := orbit_sum_level_drop hp (Nat.le_refl (p - 1)) v hf_up
    rw [Nat.sub_self] at hdrop
    exact fun y => hdrop y (vecZero p N hp.pos)
  have hscalar : ∀ (ψ : Vec p N → K) (y : Vec p N),
      xcOpPow R hp.pos α v f p ψ y = R.mul (R.chi (QPhase.nsmul p α + orbitSum hp.pos v f (vecZero p N hp.pos))) (ψ y) := by
    intro ψ y
    rw [xcOpPow_prime R hp]
    congr 1; apply R.chi_congr
    exact QPhase.eqMod1_add_congr (QPhase.eqMod1_refl _) (horb_const y)
  refine ⟨hscalar, ?_⟩
  rintro ⟨ψ, y0, hne, hfix⟩ φ y
  have hpow_fix : ∀ t u, xcOpPow R hp.pos α v f t ψ u = ψ u := by
    intro t; induction t with
    | zero => intro u; rfl
    | succ m ihm =>
      intro u; simp only [xcOpPow]
      have heq : xcOpPow R hp.pos α v f m ψ = ψ := funext ihm
      rw [heq]; exact hfix u
  have hy0 := hpow_fix p y0
  rw [hscalar ψ y0] at hy0
  have hq0 : QPhase.EqMod1 (QPhase.nsmul p α + orbitSum hp.pos v f (vecZero p N hp.pos)) 0 := by
    by_cases h : QPhase.EqMod1 (QPhase.nsmul p α + orbitSum hp.pos v f (vecZero p N hp.pos)) 0
    · exact h
    · exact absurd (R.phase_eig_zero _ _ h hy0) hne
  rw [hscalar φ y, R.chi_congr _ _ hq0, R.chi_zero, R.one_mul]

/--
**Theorem 5b (On-Site Phase Stripping — Resolving the Heuristic Gap of Section V of `arXiv:2610.00464v1`)**:
For every prime `p`, every `ℓ`, and every `k ≤ p - 1`, every `φ ∈ 𝒞_d^{(k + 1), ℓ}` decomposes
as a strictly on-site linear phase `c_0 + ∑_i c_i x_i` (`p² · c_i ≡ 0 (mod 1)`) plus a pure
`μ_p`-valued phase `g` satisfying `p · g(x) ≡ 0 (mod 1)` everywhere!
-/
theorem onsite_phase_stripping {p ℓ k : Nat} (hp : IsPrime p) (hk : k ≤ p - 1)
    (φ : Vec p ℓ → QPhase) (hφ : InDiagClifford p ℓ hp.pos (k + 1) φ) :
    ∃ (c0 : QPhase) (c : Fin ℓ → QPhase),
      (∀ i : Fin ℓ, QPhase.EqMod1 (QPhase.nsmul (p * p) (c i)) 0) ∧
      ∀ x : Vec p ℓ,
        QPhase.EqMod1
          (QPhase.nsmul p (φ x - (c0 + QPhase.sumList (List.finRange ℓ) (fun i => QPhase.nsmul (x i).val (c i)))))
          0 := by
  have hφ_up : InDiagClifford p ℓ hp.pos p φ := inDiagClifford_mono_le (by have := hp.1; omega) hφ
  have hdrop := p_mul_level_drop hp (show p - 1 ≤ p by omega) hφ_up
  have hsub1 : p - (p - 1) = 1 := by have := hp.1; omega
  rw [hsub1] at hdrop
  let h : Vec p ℓ → QPhase := fun x => QPhase.nsmul p (φ x)
  let c0 : QPhase := QPhase.divNat (h (vecZero p ℓ hp.pos)) p hp.pos
  let c : Fin ℓ → QPhase := fun i => QPhase.divNat (delta hp.pos (vecBasis hp.pos i) h (vecZero p ℓ hp.pos)) p hp.pos
  have hp_div : ∀ q : QPhase, QPhase.EqMod1 (QPhase.nsmul p (QPhase.divNat q p hp.pos)) q := by
    intro q; apply QPhase.eqMod1_of_eqQ
    unfold QPhase.nsmul QPhase.zsmul QPhase.divNat QPhase.EqQ
    simp only [Int.natCast_mul]; grind
  have hc_order : ∀ i : Fin ℓ, QPhase.EqMod1 (QPhase.nsmul (p * p) (c i)) 0 := by
    intro i
    have hconst : ∀ y : Vec p ℓ, QPhase.EqMod1 (delta hp.pos (vecBasis hp.pos i) h y)
        (delta hp.pos (vecBasis hp.pos i) h (vecZero p ℓ hp.pos)) := fun y => hdrop (vecBasis hp.pos i) y (vecZero p ℓ hp.pos)
    have htele : ∀ t : Nat,
        QPhase.EqMod1 (h (vecScale hp.pos t (vecBasis hp.pos i)) - h (vecZero p ℓ hp.pos))
          (QPhase.nsmul t (delta hp.pos (vecBasis hp.pos i) h (vecZero p ℓ hp.pos))) := by
      intro t; induction t with
      | zero =>
        rw [vecScale_zero]
        exact QPhase.eqMod1_trans (QPhase.eqMod1_sub_self _) (QPhase.eqMod1_symm (QPhase.eqMod1_zero_zsmul _))
      | succ m ihm =>
        have hstep : vecAdd hp.pos (vecScale hp.pos m (vecBasis hp.pos i)) (vecBasis hp.pos i) =
                     vecScale hp.pos (m + 1) (vecBasis hp.pos i) := by
          funext j; apply Fin.ext; simp only [vecAdd, vecScale]
          rw [Nat.mod_add_mod, Nat.add_mul, Nat.one_mul]
        have hdiff : QPhase.EqMod1
            (h (vecScale hp.pos (m + 1) (vecBasis hp.pos i)) - h (vecZero p ℓ hp.pos))
            ((h (vecScale hp.pos m (vecBasis hp.pos i)) - h (vecZero p ℓ hp.pos)) +
             delta hp.pos (vecBasis hp.pos i) h (vecScale hp.pos m (vecBasis hp.pos i))) := by
          unfold delta; rw [hstep]
          generalize h (vecScale hp.pos (m + 1) (vecBasis hp.pos i)) = A
          generalize h (vecScale hp.pos m (vecBasis hp.pos i)) = B
          generalize h (vecZero p ℓ hp.pos) = C
          apply QPhase.eqMod1_of_eqQ; unfold QPhase.EqQ
          change (A.num * (C.den : Int) + (-C.num) * (A.den : Int)) * (((B.den * C.den) * (A.den * B.den) : Nat) : Int) =
                 ((B.num * (C.den : Int) + (-C.num) * (B.den : Int)) * ((A.den * B.den : Nat) : Int) +
                  (A.num * (B.den : Int) + (-B.num) * (A.den : Int)) * ((B.den * C.den : Nat) : Int)) * ((A.den * C.den : Nat) : Int)
          simp only [Int.natCast_mul]; grind
        refine QPhase.eqMod1_trans hdiff ?_
        refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr ihm (hconst _)) ?_
        have : QPhase.EqMod1 (QPhase.nsmul m (delta hp.pos (vecBasis hp.pos i) h (vecZero p ℓ hp.pos)) +
                              QPhase.nsmul 1 (delta hp.pos (vecBasis hp.pos i) h (vecZero p ℓ hp.pos)))
                             (QPhase.nsmul (m + 1) (delta hp.pos (vecBasis hp.pos i) h (vecZero p ℓ hp.pos))) := by
          simp only [QPhase.nsmul, Int.natCast_add]; exact QPhase.eqMod1_symm (QPhase.eqMod1_add_zsmul _ _ _)
        refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (QPhase.eqMod1_refl _) ?_) this
        exact QPhase.eqMod1_symm (QPhase.eqMod1_one_zsmul _)
    have hp0 := htele p
    have hvp : vecScale hp.pos p (vecBasis hp.pos i) = vecZero p ℓ hp.pos := by
      funext j; apply Fin.ext; simp [vecScale, vecZero, Nat.mul_mod_right]
    rw [hvp] at hp0
    have hd0 : QPhase.EqMod1 (QPhase.nsmul p (delta hp.pos (vecBasis hp.pos i) h (vecZero p ℓ hp.pos))) 0 :=
      QPhase.eqMod1_trans (QPhase.eqMod1_symm hp0) (QPhase.eqMod1_sub_self _)
    have hassoc : QPhase.EqMod1 (QPhase.nsmul (p * p) (c i)) (QPhase.nsmul p (QPhase.nsmul p (c i))) := by
      apply QPhase.eqMod1_of_eqQ; unfold QPhase.nsmul QPhase.zsmul QPhase.EqQ; simp only [Int.natCast_mul]; grind
    exact QPhase.eqMod1_trans hassoc (QPhase.eqMod1_trans (QPhase.eqMod1_zsmul_congr _ (hp_div _)) hd0)
  have haff : ∀ x : Vec p ℓ,
      QPhase.EqMod1 (h x)
        (h (vecZero p ℓ hp.pos) +
         QPhase.sumList (List.finRange ℓ) (fun i => QPhase.nsmul (x i).val (delta hp.pos (vecBasis hp.pos i) h (vecZero p ℓ hp.pos)))) := by
    intro x
    have hstep_add : ∀ (y : Vec p ℓ) (i : Fin ℓ) (t : Nat),
        QPhase.EqMod1 (h (vecAdd hp.pos y (vecScale hp.pos t (vecBasis hp.pos i))))
          (h y + QPhase.nsmul t (delta hp.pos (vecBasis hp.pos i) h (vecZero p ℓ hp.pos))) := by
      intro y i t; induction t with
      | zero =>
        rw [vecScale_zero]
        have hz : vecAdd hp.pos y (vecZero p ℓ hp.pos) = y := by
          funext j; apply Fin.ext; simp [vecAdd, vecZero, Nat.mod_eq_of_lt (y j).isLt]
        rw [hz]
        exact QPhase.eqMod1_symm (QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (QPhase.eqMod1_refl _) (QPhase.eqMod1_zero_zsmul _)) (QPhase.eqMod1_add_zero _))
      | succ m ihm =>
        have hvs : vecAdd hp.pos y (vecScale hp.pos (m + 1) (vecBasis hp.pos i)) =
                   vecAdd hp.pos (vecAdd hp.pos y (vecScale hp.pos m (vecBasis hp.pos i))) (vecBasis hp.pos i) := by
          funext j; apply Fin.ext; simp only [vecAdd, vecScale]
          have hL : ((y j).val + ((m + 1) * (vecBasis hp.pos i j).val) % p) % p =
                    ((y j).val + m * (vecBasis hp.pos i j).val + (vecBasis hp.pos i j).val) % p := by
            rw [Nat.add_mod_mod, Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
          have hR : (((y j).val + (m * (vecBasis hp.pos i j).val) % p) % p + (vecBasis hp.pos i j).val) % p =
                    ((y j).val + m * (vecBasis hp.pos i j).val + (vecBasis hp.pos i j).val) % p := by
            rw [Nat.mod_add_mod, Nat.add_assoc, ← Nat.add_mod_mod (y j).val, Nat.mod_add_mod, Nat.add_mod_mod, ← Nat.add_assoc]
          rw [hL, hR]
        rw [hvs]
        have hd : QPhase.EqMod1 (h (vecAdd hp.pos (vecAdd hp.pos y (vecScale hp.pos m (vecBasis hp.pos i))) (vecBasis hp.pos i)))
            (h (vecAdd hp.pos y (vecScale hp.pos m (vecBasis hp.pos i))) +
             delta hp.pos (vecBasis hp.pos i) h (vecAdd hp.pos y (vecScale hp.pos m (vecBasis hp.pos i)))) := by
          unfold delta
          exact QPhase.eqMod1_symm (QPhase.eqMod1_trans (QPhase.eqMod1_add_comm _ _) (QPhase.eqMod1_sub_add_cancel _ _))
        refine QPhase.eqMod1_trans hd ?_
        refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr ihm (hdrop (vecBasis hp.pos i) _ (vecZero p ℓ hp.pos))) ?_
        refine QPhase.eqMod1_trans (QPhase.eqMod1_add_assoc _ _ _) ?_
        apply QPhase.eqMod1_add_congr (QPhase.eqMod1_refl _)
        have : QPhase.EqMod1 (QPhase.nsmul m (delta hp.pos (vecBasis hp.pos i) h (vecZero p ℓ hp.pos)) +
                              QPhase.nsmul 1 (delta hp.pos (vecBasis hp.pos i) h (vecZero p ℓ hp.pos)))
                             (QPhase.nsmul (m + 1) (delta hp.pos (vecBasis hp.pos i) h (vecZero p ℓ hp.pos))) := by
          simp only [QPhase.nsmul, Int.natCast_add]; exact QPhase.eqMod1_symm (QPhase.eqMod1_add_zsmul _ _ _)
        refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (QPhase.eqMod1_refl _) ?_) this
        exact QPhase.eqMod1_symm (QPhase.eqMod1_one_zsmul _)
    let pref : Nat → Vec p ℓ := fun m j => if j.val < m then x j else ⟨0, hp.pos⟩
    have hpref : ∀ m, m ≤ ℓ →
        QPhase.EqMod1 (h (pref m))
          (h (vecZero p ℓ hp.pos) +
           QPhase.sumQ m (fun idx => if hi : idx < ℓ then QPhase.nsmul (x ⟨idx, hi⟩).val (delta hp.pos (vecBasis hp.pos ⟨idx, hi⟩) h (vecZero p ℓ hp.pos)) else 0)) := by
      intro m; induction m with
      | zero =>
        intro _
        have h0 : pref 0 = vecZero p ℓ hp.pos := by funext j; simp [pref, vecZero]
        rw [h0]; exact QPhase.eqMod1_symm (QPhase.eqMod1_add_zero _)
      | succ t iht =>
        intro ht
        have htℓ : t < ℓ := by omega
        have hnext : pref (t + 1) = vecAdd hp.pos (pref t) (vecScale hp.pos (x ⟨t, htℓ⟩).val (vecBasis hp.pos ⟨t, htℓ⟩)) := by
          funext j; apply Fin.ext
          by_cases hjt : j.val < t
          · have hne : j ≠ ⟨t, htℓ⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            simp [pref, hjt, show j.val < t + 1 by omega, vecAdd, vecScale, vecBasis, hne, Nat.mod_eq_of_lt (x j).isLt]
          · by_cases hje : j.val = t
            · have hfin : j = ⟨t, htℓ⟩ := Fin.ext hje
              rw [hfin]
              simp [pref, show t < t + 1 by omega, vecAdd, vecScale, vecBasis,
                    Nat.mod_eq_of_lt (show 1 < p by have := hp.1; omega),
                    Nat.mod_eq_of_lt (x ⟨t, htℓ⟩).isLt]
            · have hne : j ≠ ⟨t, htℓ⟩ := fun h => hje (congrArg Fin.val h)
              simp [pref, hjt, show ¬(j.val < t + 1) by omega, vecAdd, vecScale, vecBasis, hne, Nat.zero_mod]
        rw [hnext]
        refine QPhase.eqMod1_trans (hstep_add (pref t) ⟨t, htℓ⟩ (x ⟨t, htℓ⟩).val) ?_
        refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (iht (by omega)) (QPhase.eqMod1_refl _)) ?_
        simp only [QPhase.sumQ, htℓ, ↓reduceDIte]
        exact QPhase.eqMod1_add_assoc _ _ _
    have hfull := hpref ℓ (Nat.le_refl ℓ)
    have hpref_full : pref ℓ = x := by funext j; simp [pref, j.isLt]
    rw [hpref_full] at hfull
    exact QPhase.eqMod1_trans hfull (QPhase.eqMod1_add_congr (QPhase.eqMod1_refl _)
      (eqMod1_sumQ_eq_sumList_finRange ℓ (fun i => QPhase.nsmul (x i).val (delta hp.pos (vecBasis hp.pos i) h (vecZero p ℓ hp.pos)))))
  refine ⟨c0, c, hc_order, fun x => ?_⟩
  refine QPhase.eqMod1_trans (QPhase.eqMod1_zsmul_sub (p : Int) _ _) ?_
  have hRHS : QPhase.EqMod1
      (QPhase.nsmul p (c0 + QPhase.sumList (List.finRange ℓ) (fun i => QPhase.nsmul (x i).val (c i))))
      (h (vecZero p ℓ hp.pos) +
       QPhase.sumList (List.finRange ℓ) (fun i => QPhase.nsmul (x i).val (delta hp.pos (vecBasis hp.pos i) h (vecZero p ℓ hp.pos)))) := by
    refine QPhase.eqMod1_trans (QPhase.eqMod1_zsmul_add (p : Int) _ _) ?_
    apply QPhase.eqMod1_add_congr (hp_div _)
    refine QPhase.eqMod1_trans (QPhase.eqMod1_symm (QPhase.eqMod1_sumList_zsmul (List.finRange ℓ) (p : Int) _)) ?_
    apply QPhase.eqMod1_sumList_congr; intro i _
    have hcomm : QPhase.EqMod1 (QPhase.nsmul p (QPhase.nsmul (x i).val (c i))) (QPhase.nsmul (x i).val (QPhase.nsmul p (c i))) := by
      apply QPhase.eqMod1_of_eqQ; unfold QPhase.nsmul QPhase.zsmul QPhase.EqQ; grind
    exact QPhase.eqMod1_trans hcomm (QPhase.eqMod1_zsmul_congr _ (hp_div _))
  exact QPhase.eqMod1_trans (QPhase.eqMod1_sub_congr (haff x) hRHS) (QPhase.eqMod1_sub_self _)

/-! ## 4. Theorem 5c: Complete Vanishing of Else–Nayak Type-I & Type-II Invariants for `k ≤ p - 1` -/

/--
**Theorem 5c (Else–Nayak Type-I & Type-II Boundary Anomaly Obstruction for `k ≤ p - 1`)**:
For every prime `p` and every `1 ≤ k ≤ p - 1`, any two 1D `X𝒞_d^{(k)}` segment symmetries
`U_M(g) = X(v_g) D[f_g]` and `U_M(h) = X(v_h) D[f_h]` (`f_g, f_h ∈ 𝒞_d^{(k), N}`) satisfy:
1. **Type-I Vanishing**: `orbitSum v_g f_g` is constant mod 1 (`U_M(g)^p ∈ U(1) · I`), AND
2. **Type-II Vanishing**: the commutator phase `γ_{g,h} = Δ_{v_h} f_g - Δ_{v_g} f_h` lies in
   `𝒞_d^{(k - 1), N}` and its `p`-fold orbit sum along ANY shift `w` vanishes identically mod 1
   whenever `γ_{g,h}(0) ≡ 0 (mod 1)`!
-/
theorem else_nayak_typeI_typeII_vanishing {p N k : Nat} (hp : IsPrime p)
    (hk1 : k ≥ 1) (hk : k ≤ p - 1)
    (vg vh : Vec p N) (fg fh : Vec p N → QPhase)
    (hfg : InDiagClifford p N hp.pos k fg) (hfh : InDiagClifford p N hp.pos k fh) :
    (∀ x y : Vec p N, QPhase.EqMod1 (orbitSum hp.pos vg fg x) (orbitSum hp.pos vg fg y)) ∧
    (InDiagClifford p N hp.pos (k - 1) (fun x => delta hp.pos vh fg x - delta hp.pos vg fh x)) ∧
    (QPhase.EqMod1 (delta hp.pos vh fg (vecZero p N hp.pos) - delta hp.pos vg fh (vecZero p N hp.pos)) 0 →
     ∀ (w x : Vec p N),
       QPhase.EqMod1 (orbitSum hp.pos w (fun y => delta hp.pos vh fg y - delta hp.pos vg fh y) x) 0) := by
  have htype1 : ∀ x y : Vec p N, QPhase.EqMod1 (orbitSum hp.pos vg fg x) (orbitSum hp.pos vg fg y) := by
    have hup : InDiagClifford p N hp.pos (p - 1) fg := inDiagClifford_mono_le hk hfg
    have hd := orbit_sum_level_drop hp (Nat.le_refl (p - 1)) vg hup
    rw [Nat.sub_self] at hd; exact hd
  have hcomm_lvl : InDiagClifford p N hp.pos (k - 1) (fun x => delta hp.pos vh fg x - delta hp.pos vg fh x) := by
    have hkm : (k - 1) + 1 = k := by omega
    rw [← hkm] at hfg hfh
    exact inDiagClifford_sub (hfg vh) (hfh vg)
  refine ⟨htype1, hcomm_lvl, fun h0 w x => ?_⟩
  exact orbit_sum_zero_of_le_sub_two hp (by omega) w _ hcomm_lvl h0 x

/-! ## 5. Theorem 5d: Exact Saturation at `k = p` via the 1D Carry Symmetry -/

/-- Nearest-neighbor carry edge phase on `ℤ_p^2`:
`θ(x, y) := C_p(x, (y - x) mod p) / p = (if x > y then 1/p else 0)`. -/
def carryEdgePhase {p : Nat} (hp : p > 0) (x y : Fin p) : QPhase :=
  QPhase.mkFrac (modCarry p x.val ((y.val + p - x.val) % p) : Int) p hp

/-- Exact characterization `C_p(x, (y - x) mod p) = if x > y then 1 else 0`. -/
theorem modCarry_sub_eq_gt {p : Nat} (hp : p > 0) (x y : Fin p) :
    modCarry p x.val ((y.val + p - x.val) % p) = if x.val > y.val then 1 else 0 := by
  have hx := x.isLt; have hy := y.isLt
  unfold modCarry
  by_cases hgt : x.val > y.val
  · simp only [hgt, ↓reduceIte]
    have hmod : (y.val + p - x.val) % p = y.val + p - x.val := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have hsum : x.val + (y.val + p - x.val) = y.val + p := by omega
    rw [hsum]
    have hd := Nat.div_add_mod (y.val + p) p
    have hm : (y.val + p) % p = y.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hy]
    rw [hm] at hd
    have : p * ((y.val + p) / p) = p * 1 := by omega
    exact Nat.eq_of_mul_eq_mul_left hp this
  · simp only [hgt, ↓reduceIte]
    have hrew : y.val + p - x.val = (y.val - x.val) + p := by omega
    have hmod : (y.val + p - x.val) % p = y.val - x.val := by
      rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have hsum : x.val + (y.val - x.val) = y.val := by omega
    rw [hsum]; exact Nat.div_eq_of_lt hy

/-- Helper: `(List.finRange m).map Fin.val = List.range m`. -/
theorem map_val_finRange_aux (m : Nat) : (List.finRange m).map Fin.val = List.range m := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2; simp

/-- Exact `p`-fold orbit sum of the nearest-neighbor carry edge phase under `(x, y) ↦ (x+1, y+1)`:
`∑_{r=0}^{p-1} θ(x + r, y + r) ≡ (y - x) / p (mod 1)`! -/
theorem carryEdgePhase_orbit_sum {p : Nat} (hp : IsPrime p) (x y : Fin p) :
    QPhase.EqMod1
      (QPhase.sumQ p (fun r => carryEdgePhase hp.pos ⟨(x.val + r) % p, Nat.mod_lt _ hp.pos⟩
                                                    ⟨(y.val + r) % p, Nat.mod_lt _ hp.pos⟩))
      (QPhase.mkFrac ((y.val : Int) - (x.val : Int)) p hp.pos) := by
  have hsum_num : ∀ m,
      QPhase.EqMod1
        (QPhase.sumQ m (fun r => carryEdgePhase hp.pos ⟨(x.val + r) % p, Nat.mod_lt _ hp.pos⟩
                                                       ⟨(y.val + r) % p, Nat.mod_lt _ hp.pos⟩))
        (QPhase.mkFrac ((sumNat m (fun r => if (x.val + r) % p > (y.val + r) % p then 1 else 0) : Nat) : Int) p hp.pos) := by
    intro m; induction m with
    | zero =>
      simp only [QPhase.sumQ, sumNat]
      exact QPhase.eqMod1_of_eqQ (by change 0 * (p : Int) = 0 * (1 : Int); simp)
    | succ k ihk =>
      simp only [QPhase.sumQ, sumNat]
      have hterm : carryEdgePhase hp.pos ⟨(x.val + k) % p, Nat.mod_lt _ hp.pos⟩ ⟨(y.val + k) % p, Nat.mod_lt _ hp.pos⟩ =
          QPhase.mkFrac ((if (x.val + k) % p > (y.val + k) % p then 1 else 0 : Nat) : Int) p hp.pos := by
        unfold carryEdgePhase
        rw [modCarry_sub_eq_gt hp.pos ⟨(x.val + k) % p, Nat.mod_lt _ hp.pos⟩ ⟨(y.val + k) % p, Nat.mod_lt _ hp.pos⟩]
      rw [hterm]
      refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr ihk (QPhase.eqMod1_refl _)) ?_
      apply QPhase.eqMod1_of_eqQ; unfold QPhase.EqQ
      generalize sumNat k (fun r => if (x.val + r) % p > (y.val + r) % p then 1 else 0) = A
      generalize (if (x.val + k) % p > (y.val + k) % p then 1 else 0) = B
      change ((A : Int) * (p : Int) + (B : Int) * (p : Int)) * (p : Int) =
             (((A + B : Nat) : Int)) * ((p * p : Nat) : Int)
      simp only [Int.natCast_add, Int.natCast_mul]; grind
  refine QPhase.eqMod1_trans (hsum_num p) ?_
  let d := (x.val + p - y.val) % p
  have hd_lt : d < p := Nat.mod_lt _ hp.pos
  have hx := x.isLt; have hy := y.isLt
  have hsum_eq : sumNat p (fun r => if (x.val + r) % p > (y.val + r) % p then 1 else 0) =
      sumNat p (fun s => if (s + d) % p > s then 1 else 0) := by
    have hcountP : ∀ (P : Nat → Bool) (m : Nat),
        sumNat m (fun k => if P k = true then 1 else 0) =
        ((List.finRange m).filter (fun j : Fin m => P j.val)).length := by
      intro P m
      have hlen_map : ∀ (xs : List (Fin m)),
          (xs.filter (fun j => P j.val)).length =
          xs.foldr (fun j acc => (if P j.val = true then 1 else 0) + acc) 0 := by
        intro xs; induction xs with
        | nil => rfl
        | cons a tl ih =>
          simp only [List.filter_cons, List.foldr_cons]
          cases hPa : P a.val <;> simp [ih] <;> omega
      rw [hlen_map]
      have hfold : ∀ (k : Nat) (F : Nat → Nat),
          sumNat k F = (List.range k).foldr (fun j acc => F j + acc) 0 := by
        intro k F; induction k with
        | zero => rfl
        | succ t iht =>
          rw [List.range_succ, List.foldr_append]
          simp only [sumNat, List.foldr_cons, List.foldr_nil, Nat.add_zero]
          have hadd_acc : ∀ (l : List Nat) (c : Nat),
              l.foldr (fun j acc => F j + acc) c = l.foldr (fun j acc => F j + acc) 0 + c := by
            intro l c; induction l with
            | nil => simp
            | cons a rest ihr => simp only [List.foldr_cons, ihr]; omega
          rw [hadd_acc, ← iht]
      rw [hfold m (fun k => if P k = true then 1 else 0), ← map_val_finRange_aux m, List.foldr_map]
    have h1 := hcountP (fun r => decide ((x.val + r) % p > (y.val + r) % p)) p
    have h2 := hcountP (fun s => decide ((s + d) % p > s)) p
    simp only [decide_eq_true_eq] at h1 h2
    rw [h1, h2]
    let fwd : Fin p → Fin p := fun r => ⟨(y.val + r.val) % p, Nat.mod_lt _ hp.pos⟩
    let bwd : Fin p → Fin p := fun s => ⟨(s.val + p - y.val) % p, Nat.mod_lt _ hp.pos⟩
    have hleft : ∀ r : Fin p, bwd (fwd r) = r := by
      intro r; apply Fin.ext; dsimp only [fwd, bwd]
      have hr := r.isLt
      apply mod_add_cancel (S := y.val) hp.pos (Nat.mod_lt _ hp.pos) hr
      rw [Nat.add_mod_mod]
      have hlt := Nat.mod_lt (y.val + r.val) hp.pos
      have : y.val + ((y.val + r.val) % p + p - y.val) = (y.val + r.val) % p + p := by omega
      rw [this, Nat.add_mod_right, Nat.mod_mod]
    have hright : ∀ s : Fin p, fwd (bwd s) = s := by
      intro s; apply Fin.ext; dsimp only [fwd, bwd]
      have hs := s.isLt
      rw [Nat.add_mod_mod]
      have : y.val + (s.val + p - y.val) = s.val + p := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hs]
    have hpred : ∀ r : Fin p,
        decide ((x.val + r.val) % p > (y.val + r.val) % p) = decide (((fwd r).val + d) % p > (fwd r).val) := by
      intro r; congr 1
      have hxr : (x.val + r.val) % p = ((fwd r).val + d) % p := by
        dsimp only [fwd, d]
        rw [Nat.add_mod ((y.val + r.val) % p), Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
        have hsum : y.val + r.val + (x.val + p - y.val) = (x.val + r.val) + p := by omega
        rw [hsum, Nat.add_mod_right]
      rw [hxr]
    let L1 := (List.finRange p).filter (fun r : Fin p => decide ((x.val + r.val) % p > (y.val + r.val) % p))
    let L2 := (List.finRange p).filter (fun s : Fin p => decide ((s.val + d) % p > s.val))
    have hnd1 : (L1.map fwd).Nodup :=
      nodup_map_inj_on (nodup_filter_aux _ (List.nodup_finRange p))
        (fun a _ b _ heq => by have := congrArg bwd heq; rwa [hleft a, hleft b] at this)
    have hnd2 : L2.Nodup := nodup_filter_aux _ (List.nodup_finRange p)
    have hmem : ∀ s : Fin p, s ∈ L1.map fwd ↔ s ∈ L2 := by
      intro s; constructor
      · intro hs; rw [List.mem_map] at hs; obtain ⟨r, hr, rfl⟩ := hs
        simp only [L1, L2, List.mem_filter, List.mem_finRange, true_and] at hr ⊢
        rwa [← hpred r]
      · intro hs; rw [List.mem_map]; refine ⟨bwd s, ?_, hright s⟩
        simp only [L1, L2, List.mem_filter, List.mem_finRange, true_and] at hs ⊢
        rw [hpred (bwd s), hright s]; exact hs
    have hperm := (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr hmem
    have := List.Perm.length_eq hperm
    rwa [List.length_map] at this
  rw [hsum_eq]
  have hcount_d : ∀ m, m ≤ p →
      sumNat m (fun s => if (s + d) % p > s then 1 else 0) = if d = 0 then 0 else min m (p - d) := by
    intro m; induction m with
    | zero => intro _; simp [sumNat]
    | succ k ihk =>
      intro hk
      simp only [sumNat, ihk (by omega)]
      by_cases hd0 : d = 0
      · simp only [hd0, ↓reduceIte, Nat.add_zero, Nat.mod_eq_of_lt (show k < p by omega)]; simp
      · simp only [hd0, ↓reduceIte]
        by_cases hkd : k + d < p
        · have hm : (k + d) % p = k + d := Nat.mod_eq_of_lt hkd
          have hgt : (k + d) % p > k := by omega
          simp only [hgt, ↓reduceIte]
          have hm1 : min k (p - d) = k := Nat.min_eq_left (by omega)
          have hm2 : min (k + 1) (p - d) = k + 1 := Nat.min_eq_left (by omega)
          rw [hm1, hm2]
        · have hm : (k + d) % p = k + d - p := by
            have h1 : (k + d) % p = ((k + d - p) + p) % p := by congr 1; omega
            rw [h1, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
          have hng : ¬((k + d) % p > k) := by omega
          simp only [hng, ↓reduceIte, Nat.add_zero]
          have hm1 : min k (p - d) = p - d := Nat.min_eq_right (by omega)
          have hm2 : min (k + 1) (p - d) = p - d := Nat.min_eq_right (by omega)
          rw [hm1, hm2]
  rw [hcount_d p (Nat.le_refl p)]
  by_cases hd0 : d = 0
  · simp only [hd0, ↓reduceIte]
    have hxy : x.val = y.val := by
      have hdm := Nat.div_add_mod (x.val + p - y.val) p
      have hrem0 : (x.val + p - y.val) % p = 0 := hd0
      rw [hrem0, Nat.add_zero] at hdm
      have hq1 : (x.val + p - y.val) / p = 1 := by
        have hge1 : (x.val + p - y.val) / p ≥ 1 := by
          cases hq : (x.val + p - y.val) / p with
          | zero => rw [hq, Nat.mul_zero] at hdm; omega
          | succ _ => omega
        have hlt2 : (x.val + p - y.val) / p < 2 := by
          by_cases h2 : (x.val + p - y.val) / p ≥ 2
          · have hm : p * ((x.val + p - y.val) / p) ≥ p * 2 := Nat.mul_le_mul_left p h2
            have hp2' : p * 2 = p + p := by omega
            omega
          · omega
        omega
      rw [hq1, Nat.mul_one] at hdm; omega
    rw [hxy]; apply QPhase.eqMod1_of_eqQ; unfold QPhase.EqQ; grind
  · simp only [hd0, ↓reduceIte, Nat.min_eq_right (show p - d ≤ p by omega)]
    by_cases hge : x.val ≥ y.val
    · have hd_eq : d = x.val - y.val := by
        dsimp only [d]
        have hrew : x.val + p - y.val = (x.val - y.val) + p := by omega
        rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      refine ⟨1, ?_⟩
      change ((p - d : Nat) : Int) * (p : Int) - ((y.val : Int) - (x.val : Int)) * (p : Int) = 1 * ((p : Int) * (p : Int))
      have hcast : ((p - d : Nat) : Int) = (p : Int) - (x.val : Int) + (y.val : Int) := by omega
      grind
    · have hd_eq : d = x.val + p - y.val := Nat.mod_eq_of_lt (by omega)
      refine ⟨0, ?_⟩
      change ((p - d : Nat) : Int) * (p : Int) - ((y.val : Int) - (x.val : Int)) * (p : Int) = 0 * ((p : Int) * (p : Int))
      have hcast : ((p - d : Nat) : Int) = (y.val : Int) - (x.val : Int) := by omega
      grind

/-- Open-segment carry symmetry phase on `L ≥ 2` qudits. -/
def carrySegmentPhase {p L : Nat} (hp : p > 0) (x : Vec p L) : QPhase :=
  QPhase.sumQ (L - 1) (fun i =>
    if h : i + 1 < L then carryEdgePhase hp (x ⟨i, by omega⟩) (x ⟨i + 1, h⟩) else 0)

/-- Closed-ring carry symmetry phase on `L ≥ 2` qudits. -/
def carryRingPhase {p L : Nat} (hp : p > 0) (hL : L ≥ 2) (x : Vec p L) : QPhase :=
  QPhase.sumQ L (fun i =>
    if h : i < L then carryEdgePhase hp (x ⟨i, h⟩) (x ⟨(i + 1) % L, Nat.mod_lt _ (by omega)⟩) else 0)

/--
**Theorem 5d (Exact `k = p` Saturation of the 1D SPT Carry Symmetry)**:
For **every prime `p`** and **every chain length `L ≥ 2`**:
1. `carrySegmentPhase ∈ 𝒞_d^{(p), L}` and `carryRingPhase ∈ 𝒞_d^{(p), L}` (exact level `k = p`),
2. Closed-ring order `p`: `orbitSum 1 carryRingPhase x ≡ 0 (mod 1)` (`U_{ring}(1)^p = I`),
3. Open-segment fractionalization: `orbitSum 1 carrySegmentPhase x ≡ (x_{L-1} - x_0) / p (mod 1)`,
4. Nontrivial Else–Nayak endpoint commutator phase `-1/p ≢ 0 (mod 1)`!
-/
theorem else_nayak_k_eq_p_saturation {p L : Nat} (hp : IsPrime p) (hL : L ≥ 2) :
    let allOnes : Vec p L := fun _ => ⟨1, by have := hp.1; omega⟩
    (InDiagClifford p L hp.pos p (carrySegmentPhase hp.pos)) ∧
    (InDiagClifford p L hp.pos p (carryRingPhase hp.pos hL)) ∧
    (∀ x : Vec p L, QPhase.EqMod1 (orbitSum hp.pos allOnes (carryRingPhase hp.pos hL) x) 0) ∧
    (∀ x : Vec p L, QPhase.EqMod1 (orbitSum hp.pos allOnes (carrySegmentPhase hp.pos) x)
      (QPhase.mkFrac (((x ⟨L - 1, by omega⟩).val : Int) - ((x ⟨0, by omega⟩).val : Int)) p hp.pos)) ∧
    (∀ x0 : Fin p,
      ¬ QPhase.EqMod1 (QPhase.mkFrac (-((((x0.val + 1) % p : Nat) : Int)) - (-((x0.val : Int)))) p hp.pos) 0) := by
  intro allOnes
  have hedge_lvl : ∀ (i j : Fin L),
      InDiagClifford p L hp.pos p (fun x => carryEdgePhase hp.pos (x i) (x j)) := by
    intro i j
    have hcarry2 : InDiagClifford p 2 hp.pos p (fun z : Vec p 2 => QPhase.mkFrac (modCarry p (z ⟨0, by omega⟩).val (z ⟨1, by omega⟩).val : Int) p hp.pos) := by
      let term : Nat → Vec p 2 → QPhase := fun r z =>
        let a : Vec p 2 := fun t =>
          if t.val = 0 then ⟨r % p, Nat.mod_lt _ hp.pos⟩ else ⟨(p - r) % p, Nat.mod_lt _ hp.pos⟩
        binomPhase hp.pos a 1 z
      have hcongr : ∀ z : Vec p 2,
          QPhase.EqMod1 (QPhase.mkFrac (modCarry p (z ⟨0, by omega⟩).val (z ⟨1, by omega⟩).val : Int) p hp.pos)
            (QPhase.sumQ (p - 1) (fun r => term (r + 1) z)) := by
        intro z
        let b0 := (z ⟨0, by omega⟩).val
        let c0 := (z ⟨1, by omega⟩).val
        have hterm_val : ∀ r, r < p - 1 →
            QPhase.EqQ (term (r + 1) z)
              (QPhase.mkFrac ((binom b0 (r + 1) * binom c0 (p - (r + 1)) : Nat) : Int) p hp.pos) := by
          intro r hr
          dsimp only [term, binomPhase, binomProd]
          have h2 : prodNat 2 (fun t => if h : t < 2 then binom (z ⟨t, h⟩).val
              ((if t = 0 then ⟨(r + 1) % p, Nat.mod_lt _ hp.pos⟩
                else ⟨(p - (r + 1)) % p, Nat.mod_lt _ hp.pos⟩ : Fin p).val) else 1) =
              binom b0 (r + 1) * binom c0 (p - (r + 1)) := by
            simp only [prodNat, show (0 : Nat) < 2 by omega, show (1 : Nat) < 2 by omega, ↓reduceDIte, ↓reduceIte]
            have h10 : ¬((1 : Nat) = 0) := by omega
            simp only [h10, ↓reduceIte]
            rw [Nat.mod_eq_of_lt (show r + 1 < p by omega), Nat.mod_eq_of_lt (show p - (r + 1) < p by omega), Nat.one_mul]
          unfold QPhase.EqQ
          change ((prodNat 2 _ : Nat) : Int) * (p : Int) =
                 ((binom b0 (r + 1) * binom c0 (p - (r + 1)) : Nat) : Int) * ((p ^ 1 : Nat) : Int)
          rw [h2, Nat.pow_one]
        have hsum_num : ∀ m, m ≤ p - 1 →
            QPhase.EqMod1 (QPhase.sumQ m (fun r => term (r + 1) z))
              (QPhase.mkFrac ((sumNat m (fun r => binom b0 (r + 1) * binom c0 (p - (r + 1))) : Nat) : Int) p hp.pos) := by
          intro m; induction m with
          | zero => intro _; simp only [QPhase.sumQ, sumNat]; exact QPhase.eqMod1_of_eqQ (by change 0 * (p : Int) = 0 * (1 : Int); simp)
          | succ k ihk =>
            intro hk; simp only [QPhase.sumQ, sumNat]
            refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (ihk (by omega)) (QPhase.eqMod1_of_eqQ (hterm_val k (by omega)))) ?_
            apply QPhase.eqMod1_of_eqQ; unfold QPhase.EqQ
            generalize sumNat k (fun r => binom b0 (r + 1) * binom c0 (p - (r + 1))) = A
            generalize binom b0 (k + 1) * binom c0 (p - (k + 1)) = B
            change ((A : Int) * (p : Int) + (B : Int) * (p : Int)) * (p : Int) = (((A + B : Nat) : Int)) * ((p * p : Nat) : Int)
            simp only [Int.natCast_add, Int.natCast_mul]; grind
        refine QPhase.eqMod1_trans ?_ (QPhase.eqMod1_symm (hsum_num (p - 1) (Nat.le_refl _)))
        have hvand := binom_vandermonde b0 c0 p
        have hmid : sumNat (p + 1) (fun t => binom b0 t * binom c0 (p - t)) =
            sumNat (p - 1) (fun r => binom b0 (r + 1) * binom c0 (p - (r + 1))) := by
          have hp_eq : p = (p - 1) + 1 := by have := hp.1; omega
          have hstep1 : sumNat (p + 1) (fun t => binom b0 t * binom c0 (p - t)) =
              sumNat p (fun t => binom b0 t * binom c0 (p - t)) + binom b0 p * binom c0 (p - p) := rfl
          rw [hstep1, binom_gt (z ⟨0, by omega⟩).isLt, Nat.zero_mul, Nat.add_zero]
          have hsh : sumNat p (fun t => binom b0 t * binom c0 (p - t)) =
              binom b0 0 * binom c0 (p - 0) + sumNat (p - 1) (fun r => binom b0 (r + 1) * binom c0 (p - (r + 1))) := by
            have h1 := sumNat_succ_shift (p - 1) (fun t => binom b0 t * binom c0 (p - t))
            rwa [← hp_eq] at h1
          rw [hsh, Nat.sub_zero, binom_gt (z ⟨1, by omega⟩).isLt, Nat.mul_zero, Nat.zero_add]
        rw [hmid] at hvand; rw [← hvand]
        have hmc := modCarry_congr_binom hp b0 c0 (z ⟨0, by omega⟩).isLt (z ⟨1, by omega⟩).isLt
        let A := modCarry p b0 c0; let B := binom (b0 + c0) p
        have h1 := Nat.div_add_mod A p; have h2 := Nat.div_add_mod B p
        have hA : ((p * (A / p) + A % p : Nat) : Int) = (A : Int) := congrArg Nat.cast h1
        have hB : ((p * (B / p) + B % p : Nat) : Int) = (B : Int) := congrArg Nat.cast h2
        simp only [Int.natCast_add, Int.natCast_mul] at hA hB
        have hm : ((A % p : Nat) : Int) = ((B % p : Nat) : Int) := congrArg Nat.cast hmc
        refine ⟨((A / p : Nat) : Int) - ((B / p : Nat) : Int), ?_⟩
        change ((A : Int) * (p : Int) - (B : Int) * (p : Int)) =
               (((A / p : Nat) : Int) - ((B / p : Nat) : Int)) * ((p : Int) * (p : Int))
        grind
      have hterm_lvl : ∀ r, r < p - 1 → InDiagClifford p 2 hp.pos p (term (r + 1)) := by
        intro r hr
        let a : Vec p 2 := fun t =>
          if t.val = 0 then ⟨(r + 1) % p, Nat.mod_lt _ hp.pos⟩ else ⟨(p - (r + 1)) % p, Nat.mod_lt _ hp.pos⟩
        have hdeg : multiDeg a = p := by
          unfold multiDeg; simp only [sumNat, show (0 : Nat) < 2 by omega, show (1 : Nat) < 2 by omega, ↓reduceDIte]
          have h0 : (a ⟨0, by omega⟩).val = (r + 1) % p := rfl
          have h1 : (a ⟨1, by omega⟩).val = (p - (r + 1)) % p := rfl
          rw [h0, h1, Nat.mod_eq_of_lt (show r + 1 < p by omega), Nat.mod_eq_of_lt (show p - (r + 1) < p by omega)]; omega
        exact inDiagClifford_binomPhase hp p 1 a (Nat.le_refl 1) (by rw [hdeg]; omega)
      exact inDiagClifford_congr (fun z => QPhase.eqMod1_symm (hcongr z)) (inDiagClifford_sumQ hterm_lvl)
    let T : Vec p L → Vec p 2 := fun x t =>
      if t.val = 0 then x i else ⟨((x j).val + p - (x i).val) % p, Nat.mod_lt _ hp.pos⟩
    have hT_add : ∀ x s : Vec p L, T (vecAdd hp.pos x s) = vecAdd hp.pos (T x) (T s) := by
      intro x s; funext t; apply Fin.ext
      by_cases ht : t.val = 0
      · simp only [vecAdd, T, ht, ↓reduceIte]
      · simp only [vecAdd, T, ht, ↓reduceIte]
        have hxi := (x i).isLt; have hxj := (x j).isLt; have hsi := (s i).isLt; have hsj := (s j).isLt
        apply mod_add_cancel (S := (x i).val + (s i).val) hp.pos (Nat.mod_lt _ hp.pos) (Nat.mod_lt _ hp.pos)
        rw [Nat.add_mod_mod, Nat.add_mod_mod]
        have hL : ((x i).val + (s i).val + (((x j).val + (s j).val) % p + p - ((x i).val + (s i).val) % p)) % p =
                  ((x j).val + (s j).val) % p := by
          have hlt := Nat.mod_lt ((x i).val + (s i).val) hp.pos
          rw [← Nat.mod_add_mod ((x i).val + (s i).val)]
          have : ((x i).val + (s i).val) % p + (((x j).val + (s j).val) % p + p - ((x i).val + (s i).val) % p) =
                 ((x j).val + (s j).val) % p + p := by omega
          rw [this, Nat.add_mod_right, Nat.mod_mod]
        have hR : ((x i).val + (s i).val + (((x j).val + p - (x i).val) % p + ((s j).val + p - (s i).val) % p)) % p =
                  ((x j).val + (s j).val) % p := by
          have h1 : (x i).val + (s i).val + (((x j).val + p - (x i).val) % p + ((s j).val + p - (s i).val) % p) =
                    ((x i).val + ((x j).val + p - (x i).val) % p) + ((s i).val + ((s j).val + p - (s i).val) % p) := by omega
          rw [h1, Nat.add_mod ((x i).val + _), Nat.add_mod_mod (x i).val, Nat.add_mod_mod (s i).val]
          have e1 : (x i).val + ((x j).val + p - (x i).val) = (x j).val + p := by omega
          have e2 : (s i).val + ((s j).val + p - (s i).val) = (s j).val + p := by omega
          rw [e1, e2, Nat.add_mod_right, Nat.add_mod_right, ← Nat.add_mod]
        rw [hL, hR]
    have hpull : ∀ (K : Nat) (g : Vec p 2 → QPhase), InDiagClifford p 2 hp.pos K g →
        InDiagClifford p L hp.pos K (fun x => g (T x)) := by
      intro K; induction K with
      | zero => intro g hg x y; exact hg (T x) (T y)
      | succ m ihm =>
        intro g hg s
        have hstep : ∀ x, delta hp.pos s (fun y => g (T y)) x = delta hp.pos (T s) g (T x) := by
          intro x; dsimp only [delta]; rw [hT_add]
        exact inDiagClifford_congr (fun x => by rw [hstep x]; exact QPhase.eqMod1_refl _) (ihm _ (hg (T s)))
    exact hpull p _ hcarry2
  have horb_sumQ : ∀ (M : Nat) (F : Nat → Vec p L → QPhase) (x : Vec p L),
      QPhase.EqMod1 (orbitSum hp.pos allOnes (fun y => QPhase.sumQ M (fun i => F i y)) x)
        (QPhase.sumQ M (fun i => orbitSum hp.pos allOnes (F i) x)) := by
    intro M F x; induction M with
    | zero =>
      unfold orbitSum
      have hz : ∀ m, QPhase.EqMod1 (QPhase.sumQ m (fun _ => (0 : QPhase))) 0 := by
        intro m; induction m with
        | zero => exact QPhase.eqMod1_refl 0
        | succ t iht => exact QPhase.eqMod1_trans (QPhase.eqMod1_add_zero _) iht
      exact hz p
    | succ k ihk =>
      unfold orbitSum at ihk ⊢
      refine QPhase.eqMod1_trans (QPhase.eqMod1_sumQ_add p _ _) ?_
      exact QPhase.eqMod1_add_congr ihk (QPhase.eqMod1_refl _)
  have horb_edge : ∀ (i j : Fin L) (x : Vec p L),
      QPhase.EqMod1 (orbitSum hp.pos allOnes (fun y => carryEdgePhase hp.pos (y i) (y j)) x)
        (QPhase.mkFrac (((x j).val : Int) - ((x i).val : Int)) p hp.pos) := by
    intro i j x
    refine QPhase.eqMod1_trans ?_ (carryEdgePhase_orbit_sum hp (x i) (x j))
    unfold orbitSum
    apply QPhase.eqMod1_sumQ_congr; intro r _
    have hcoord : ∀ idx : Fin L,
        vecAdd hp.pos x (vecScale hp.pos r allOnes) idx = ⟨((x idx).val + r) % p, Nat.mod_lt _ hp.pos⟩ := by
      intro idx; apply Fin.ext; simp only [vecAdd, vecScale, allOnes]
      rw [Nat.mul_one, Nat.add_mod_mod]
    dsimp only; rw [hcoord i, hcoord j]; exact QPhase.eqMod1_refl _
  have htele : ∀ (m : Nat) (hm : m < L) (x : Vec p L),
      QPhase.EqMod1
        (QPhase.sumQ m (fun i => if h : i + 1 < L then QPhase.mkFrac (((x ⟨i + 1, h⟩).val : Int) - ((x ⟨i, by omega⟩).val : Int)) p hp.pos else 0))
        (QPhase.mkFrac (((x ⟨m, hm⟩).val : Int) - ((x ⟨0, by omega⟩).val : Int)) p hp.pos) := by
    intro m; induction m with
    | zero =>
      intro _ x; simp only [QPhase.sumQ]; apply QPhase.eqMod1_of_eqQ; unfold QPhase.EqQ
      change (0 : Int) * (p : Int) = (((x ⟨0, by omega⟩).val : Int) - ((x ⟨0, by omega⟩).val : Int)) * 1; grind
    | succ k ihk =>
      intro hk x
      simp only [QPhase.sumQ, hk, ↓reduceDIte]
      refine QPhase.eqMod1_trans (QPhase.eqMod1_add_congr (ihk (by omega) x) (QPhase.eqMod1_refl _)) ?_
      apply QPhase.eqMod1_of_eqQ; unfold QPhase.EqQ
      generalize ((x ⟨0, by omega⟩).val : Int) = A
      generalize ((x ⟨k, by omega⟩).val : Int) = B
      generalize ((x ⟨k + 1, hk⟩).val : Int) = C
      change ((B - A) * (p : Int) + (C - B) * (p : Int)) * (p : Int) = (C - A) * ((p * p : Nat) : Int)
      simp only [Int.natCast_mul]; grind
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) `carrySegmentPhase ∈ 𝒞_d^{(p), L}`
    apply inDiagClifford_sumQ; intro i hi
    have hi1 : i + 1 < L := by omega
    simp only [hi1, ↓reduceDIte]; exact hedge_lvl ⟨i, by omega⟩ ⟨i + 1, hi1⟩
  · -- (2) `carryRingPhase ∈ 𝒞_d^{(p), L}`
    apply inDiagClifford_sumQ; intro i hi
    simp only [hi, ↓reduceDIte]; exact hedge_lvl ⟨i, hi⟩ ⟨(i + 1) % L, Nat.mod_lt _ (by omega)⟩
  · -- (3) Closed ring: `orbitSum allOnes carryRingPhase x ≡ 0 (mod 1)`
    intro x
    refine QPhase.eqMod1_trans (horb_sumQ L _ x) ?_
    have hL_eq : L = (L - 1) + 1 := by omega
    have hring_split : QPhase.EqMod1
        (QPhase.sumQ ((L - 1) + 1) (fun i => orbitSum hp.pos allOnes (fun y => if h : i < L then carryEdgePhase hp.pos (y ⟨i, h⟩) (y ⟨(i + 1) % L, Nat.mod_lt _ (by omega)⟩) else 0) x))
        (QPhase.mkFrac (((x ⟨L - 1, by omega⟩).val : Int) - ((x ⟨0, by omega⟩).val : Int)) p hp.pos +
         QPhase.mkFrac (((x ⟨0, by omega⟩).val : Int) - ((x ⟨L - 1, by omega⟩).val : Int)) p hp.pos) := by
      simp only [QPhase.sumQ, show L - 1 < L by omega, ↓reduceDIte]
      apply QPhase.eqMod1_add_congr
      · refine QPhase.eqMod1_trans ?_ (htele (L - 1) (by omega) x)
        apply QPhase.eqMod1_sumQ_congr; intro i hi
        have hiL : i < L := by omega
        have hi1 : i + 1 < L := by omega
        simp only [hiL, hi1, ↓reduceDIte]
        have hfin : (⟨(i + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨i + 1, hi1⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hi1)
        rw [hfin]; exact horb_edge ⟨i, hiL⟩ ⟨i + 1, hi1⟩ x
      · have hfin : (⟨(L - 1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨0, by omega⟩ := by
          apply Fin.ext
          change (L - 1 + 1) % L = 0
          have hLL : L - 1 + 1 = L := by omega
          rw [hLL, Nat.mod_self]
        rw [hfin]; exact horb_edge ⟨L - 1, by omega⟩ ⟨0, by omega⟩ x
    have hring_split' : QPhase.EqMod1
        (QPhase.sumQ L (fun i => orbitSum hp.pos allOnes (fun y => if h : i < L then carryEdgePhase hp.pos (y ⟨i, h⟩) (y ⟨(i + 1) % L, Nat.mod_lt _ (by omega)⟩) else 0) x))
        (QPhase.mkFrac (((x ⟨L - 1, by omega⟩).val : Int) - ((x ⟨0, by omega⟩).val : Int)) p hp.pos +
         QPhase.mkFrac (((x ⟨0, by omega⟩).val : Int) - ((x ⟨L - 1, by omega⟩).val : Int)) p hp.pos) := by
      have hrew := hring_split
      rwa [← hL_eq] at hrew
    refine QPhase.eqMod1_trans hring_split' ?_
    apply QPhase.eqMod1_of_eqQ; unfold QPhase.EqQ
    generalize ((x ⟨L - 1, by omega⟩).val : Int) = A
    generalize ((x ⟨0, by omega⟩).val : Int) = B
    change ((A - B) * (p : Int) + (B - A) * (p : Int)) * 1 = 0 * ((p * p : Nat) : Int); grind
  · -- (4) Open segment: `orbitSum allOnes carrySegmentPhase x ≡ (x_{L-1} - x_0) / p (mod 1)`
    intro x
    refine QPhase.eqMod1_trans (horb_sumQ (L - 1) _ x) ?_
    refine QPhase.eqMod1_trans ?_ (htele (L - 1) (by omega) x)
    apply QPhase.eqMod1_sumQ_congr; intro i hi
    have hi1 : i + 1 < L := by omega
    simp only [hi1, ↓reduceDIte]
    exact horb_edge ⟨i, by omega⟩ ⟨i + 1, hi1⟩ x
  · -- (5) Nontrivial Else–Nayak commutator phase `-1/p ≢ 0 (mod 1)`
    intro x0 h0
    have hne : QPhase.EqMod1 (QPhase.mkFrac (-((((x0.val + 1) % p : Nat) : Int)) - (-((x0.val : Int)))) p hp.pos)
                             (QPhase.mkFrac (-1) p hp.pos) := by
      have hdm := Nat.div_add_mod (x0.val + 1) p
      have hc : ((p * ((x0.val + 1) / p) + (x0.val + 1) % p : Nat) : Int) = ((x0.val + 1 : Nat) : Int) := congrArg Nat.cast hdm
      simp only [Int.natCast_add, Int.natCast_mul] at hc
      refine ⟨((x0.val + 1) / p : Nat), ?_⟩
      change (-((((x0.val + 1) % p : Nat) : Int)) - (-((x0.val : Int)))) * (p : Int) - (-1) * (p : Int) =
             (((x0.val + 1) / p : Nat) : Int) * ((p : Int) * (p : Int))
      grind
    have hm1 := QPhase.eqMod1_trans (QPhase.eqMod1_symm hne) h0
    rw [QPhase.eqMod1_zero_iff] at hm1
    obtain ⟨z, hz⟩ := hm1
    change (-1 : Int) = z * (p : Int) at hz
    have hp2 := hp.1
    by_cases hzp : z ≥ 1
    · have : z * (p : Int) ≥ 1 * (p : Int) := Int.mul_le_mul_of_nonneg_right hzp (by omega); omega
    · by_cases hzn : z ≤ -1
      · have : z * (p : Int) ≤ (-1) * (p : Int) := Int.mul_le_mul_of_nonneg_right hzn (by omega); omega
      · have hz0 : z = 0 := by omega
        rw [hz0] at hz; simp at hz

end CliffordRadon
