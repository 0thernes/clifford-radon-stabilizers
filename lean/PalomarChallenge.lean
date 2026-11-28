module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

/-!
# Standalone Palomar Registry Challenge Contract (`PalomarChallenge.lean`)

100% self-contained zero-import Lean 4.35.0 specification of all 22 headline theorems
(`T1a`–`T6c`, incl. `T3e`/`T3f`/`T3g`) and their master conjunction (`23` Palomar Comparator
targets). Compiles in complete isolation against Lean 4.35.0 core (`lean -o ...`) with zero
local project imports so Palomar's `canonical-challenge` sandbox verifies every statement
directly without trusting any library module.

Every `sorry` below is intentional on the 23 theorem targets and matched against the
completely `sorry`-free `PalomarSolution.lean`. Excluded from `defaultTargets` so
`lake build` and `lake check --paranoid` never ingest a single `sorry`.
-/

namespace CliffordRadon.Palomar

@[expose] public section

/-! ## Standalone Definitions (Exact Mirror of `CliffordRadon.*`) -/

def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem IsPrime.pos {p : Nat} (hp : IsPrime p) : p > 0 := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hp.1

def sumNat (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => sumNat k f + f k

structure QPhase where
  num : Int
  den : Nat
  den_pos : den > 0

namespace QPhase

def zero : QPhase := ⟨0, 1, Nat.zero_lt_one⟩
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
def mul (a b : QPhase) : QPhase :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

instance : Add QPhase := ⟨add⟩
instance : Neg QPhase := ⟨neg⟩
instance : Sub QPhase := ⟨sub⟩
instance : Zero QPhase := ⟨zero⟩

def EqMod1 (a b : QPhase) : Prop :=
  ∃ z : Int, a.num * (b.den : Int) - b.num * (a.den : Int) = z * ((a.den : Int) * (b.den : Int))

def EqQ (a b : QPhase) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

def Nonneg (a : QPhase) : Prop :=
  a.num ≥ 0

def sumQ (n : Nat) (f : Nat → QPhase) : QPhase :=
  match n with
  | 0 => 0
  | k + 1 => sumQ k f + f k

def sumList {α : Type} (xs : List α) (f : α → QPhase) : QPhase :=
  match xs with
  | [] => 0
  | x :: rest => f x + sumList rest f

end QPhase

abbrev Vec (p ℓ : Nat) := Fin ℓ → Fin p

instance instDecidableEqVec (p ℓ : Nat) : DecidableEq (Vec p ℓ) := fun a b =>
  if h : ∀ i : Fin ℓ, a i = b i then isTrue (funext h)
  else isFalse (fun heq => h (fun i => congrFun heq i))

def vecZero (p ℓ : Nat) (hp : p > 0) : Vec p ℓ := fun _ => ⟨0, hp⟩

def vecAdd {p ℓ : Nat} (hp : p > 0) (x y : Vec p ℓ) : Vec p ℓ :=
  fun i => ⟨((x i).val + (y i).val) % p, Nat.mod_lt _ hp⟩

def vecSub {p ℓ : Nat} (hp : p > 0) (x y : Vec p ℓ) : Vec p ℓ :=
  fun i => ⟨((x i).val + p - (y i).val) % p, Nat.mod_lt _ hp⟩

def vecScale {p ℓ : Nat} (hp : p > 0) (c : Nat) (x : Vec p ℓ) : Vec p ℓ :=
  fun i => ⟨(c * (x i).val) % p, Nat.mod_lt _ hp⟩

def vecDot {p ℓ : Nat} (hp : p > 0) (w x : Vec p ℓ) : Fin p :=
  ⟨sumNat ℓ (fun i => if h : i < ℓ then (w ⟨i, h⟩).val * (x ⟨i, h⟩).val else 0) % p,
    Nat.mod_lt _ hp⟩

def delta {p ℓ : Nat} (hp : p > 0) (v : Vec p ℓ) (f : Vec p ℓ → QPhase) (x : Vec p ℓ) : QPhase :=
  f (vecAdd hp x v) - f x

def InDiagClifford (p ℓ : Nat) (hp : p > 0) : Nat → (Vec p ℓ → QPhase) → Prop
  | 0, f => ∀ x y : Vec p ℓ, QPhase.EqMod1 (f x) (f y)
  | L + 1, f => ∀ v : Vec p ℓ, InDiagClifford p ℓ hp L (delta hp v f)

def orbitSum {p ℓ : Nat} (hp : p > 0) (v : Vec p ℓ) (f : Vec p ℓ → QPhase) (x : Vec p ℓ) : QPhase :=
  QPhase.sumQ p (fun k => f (vecAdd hp x (vecScale hp k v)))

def allFin (p : Nat) : List (Fin p) := List.finRange p

def allVecs (p : Nat) : (ℓ : Nat) → List (Vec p ℓ)
  | 0 => [fun i => Fin.elim0 i]
  | m + 1 =>
    (allFin p).flatMap (fun a =>
      (allVecs p m).map (fun rest =>
        fun i : Fin (m + 1) =>
          if h : i.val = 0 then a else rest ⟨i.val - 1, Nat.sub_one_lt_of_le (Nat.pos_of_ne_zero h) (Nat.le_of_lt_succ i.isLt)⟩))

def radonTransform {p ℓ : Nat} (hp : p > 0) (w : Vec p ℓ)
    (f : Vec p ℓ → QPhase) (u : Vec p 1) : QPhase :=
  QPhase.sumList (allVecs p ℓ)
    (fun y => if vecDot hp w y = u ⟨0, Nat.zero_lt_one⟩ then f y else 0)

def firstNonzeroFuel {p ℓ : Nat} (w : Vec p ℓ) : Nat → Nat → Option (Fin ℓ)
  | 0, _ => none
  | fuel + 1, k =>
    if h : k < ℓ then
      if (w ⟨k, h⟩).val ≠ 0 then some ⟨k, h⟩ else firstNonzeroFuel w fuel (k + 1)
    else none

def firstNonzero {p ℓ : Nat} (w : Vec p ℓ) : Option (Fin ℓ) :=
  firstNonzeroFuel w ℓ 0

def isProjDir {p ℓ : Nat} (w : Vec p ℓ) : Bool :=
  match firstNonzero w with
  | none => false
  | some j => decide ((w j).val = 1)

def projDirs (p ℓ : Nat) : List (Vec p ℓ) :=
  (allVecs p ℓ).filter isProjDir

structure PhaseRing (K : Type) where
  zero : K
  one : K
  add : K → K → K
  mul : K → K → K
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  zero_mul : ∀ a, mul zero a = zero
  chi : QPhase → K
  chi_zero : chi 0 = one
  chi_add : ∀ a b, chi (a + b) = mul (chi a) (chi b)
  chi_congr : ∀ a b, QPhase.EqMod1 a b → chi a = chi b
  phase_eig_zero : ∀ q a, ¬ QPhase.EqMod1 q 0 → mul (chi q) a = a → a = zero

structure OnSiteStabOp (p n k : Nat) (hp : p > 0) where
  shift : Vec p n
  sitePhases : Fin n → Vec p 1 → QPhase
  level_ok : ∀ i : Fin n, InDiagClifford p 1 hp k (sitePhases i)

def OnSiteStabOp.act {p n k : Nat} {hp : p > 0} {K : Type} (R : PhaseRing K)
    (op : OnSiteStabOp p n k hp) (ψ : Vec p n → K) (y : Vec p n) : K :=
  let y_prev := vecSub hp y op.shift
  let totPhase := QPhase.sumList (List.finRange n) (fun i => op.sitePhases i (fun _ => y_prev i))
  R.mul (R.chi totPhase) (ψ y_prev)

def projFirst {p ℓ n1 r : Nat} (y : Vec p (ℓ + n1 + r)) : Vec p ℓ :=
  fun j => y ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_trans (Nat.le_add_right ℓ n1) (Nat.le_add_right (ℓ + n1) r))⟩

def projMid {p ℓ n1 r : Nat} (y : Vec p (ℓ + n1 + r)) : Vec p n1 :=
  fun a => y ⟨ℓ + a.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left a.isLt ℓ) (Nat.le_add_right (ℓ + n1) r)⟩

def projLast {p ℓ n1 r : Nat} (y : Vec p (ℓ + n1 + r)) : Vec p r :=
  fun b => y ⟨ℓ + n1 + b.val, Nat.add_lt_add_left b.isLt (ℓ + n1)⟩

def matVecAffine {p ℓ m : Nat} (hp : p > 0) (M : Fin m → Vec p ℓ) (c : Vec p m) (x : Vec p ℓ) : Vec p m :=
  fun a => ⟨((vecDot hp (M a) x).val + (c a).val) % p, Nat.mod_lt _ hp⟩

def cczQubitPhase (ℓ : Nat) (x : Vec 2 ℓ) : QPhase :=
  if ∀ i : Fin ℓ, (x i).val = 1 then QPhase.mkFrac 1 2 (Nat.zero_lt_succ 1) else 0

def cczPhase {p : Nat} (hp : p > 0) (x : Vec p 3) : QPhase :=
  QPhase.mkFrac (((x ⟨0, Nat.zero_lt_succ 2⟩).val * (x ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩).val * (x ⟨2, Nat.lt_succ_self 2⟩).val : Nat) : Int) p hp

def modCarry (p b c : Nat) : Nat := (b + c) / p

def tqdTypeIPhase {p : Nat} (hp : p > 0) (x : Vec p 3) : QPhase :=
  QPhase.mkFrac (((x ⟨0, Nat.zero_lt_succ 2⟩).val * modCarry p (x ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩).val (x ⟨2, Nat.lt_succ_self 2⟩).val : Nat) : Int) p hp

def xcOpAct {K : Type} (R : PhaseRing K) {p N : Nat} (hp : p > 0)
    (α : QPhase) (v : Vec p N) (f : Vec p N → QPhase) (ψ : Vec p N → K) (y : Vec p N) : K :=
  R.mul (R.chi (α + f (vecSub hp y v))) (ψ (vecSub hp y v))

def xcOpPow {K : Type} (R : PhaseRing K) {p N : Nat} (hp : p > 0)
    (α : QPhase) (v : Vec p N) (f : Vec p N → QPhase) : Nat → (Vec p N → K) → (Vec p N → K)
  | 0, ψ => ψ
  | t + 1, ψ => xcOpAct R hp α v f (xcOpPow R hp α v f t ψ)

def carryEdgePhase {p : Nat} (hp : p > 0) (x y : Fin p) : QPhase :=
  QPhase.mkFrac (modCarry p x.val ((y.val + p - x.val) % p) : Int) p hp

def carrySegmentPhase {p L : Nat} (hp : p > 0) (x : Vec p L) : QPhase :=
  QPhase.sumQ (L - 1) (fun i =>
    if h : i + 1 < L then carryEdgePhase hp (x ⟨i, Nat.lt_trans (Nat.lt_succ_self i) h⟩) (x ⟨i + 1, h⟩) else 0)

def carryRingPhase {p L : Nat} (hp : p > 0) (hL : L ≥ 2) (x : Vec p L) : QPhase :=
  QPhase.sumQ L (fun i =>
    if h : i < L then carryEdgePhase hp (x ⟨i, h⟩) (x ⟨(i + 1) % L, Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hL)⟩) else 0)

structure QComplex where
  re : QPhase
  im : QPhase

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

def unifMean {p ℓ : Nat} (hp : p > 0) (Φ : Vec p ℓ → QPhase) : QPhase :=
  QPhase.divNat (QPhase.sumList (allVecs p ℓ) Φ) (p ^ ℓ) (Nat.pow_pos hp)

def unifCov {p ℓ : Nat} (hp : p > 0) (Φ_a Φ_b : Vec p ℓ → QPhase) : QPhase :=
  unifMean hp (fun x => QPhase.mul (Φ_a x) (Φ_b x)) -
  QPhase.mul (unifMean hp Φ_a) (unifMean hp Φ_b)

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
  F_phase_inv : ∀ (q : QPhase) (z : K), F (mulK (chi q) z) = F z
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

def affineAnc {p ℓ m : Nat} (hp : p > 0) (A : Fin m → Vec p ℓ) (d : Vec p m) (x : Vec p ℓ) : Vec p m :=
  fun j => ⟨((vecDot hp (A j) x).val + (d j).val) % p, Nat.mod_lt _ hp⟩

def linearAnc {p ℓ m : Nat} (hp : p > 0) (A : Fin m → Vec p ℓ) (u : Vec p ℓ) : Vec p m :=
  fun j => vecDot hp (A j) u

def weylExpectBase {K M : Type} (R : MomentRing K M) {p ℓ : Nat} (hp : p > 0)
    (ampPair : Vec p ℓ → Vec p ℓ → K) (a b : Vec p ℓ) : K :=
  sumK R (allVecs p ℓ) (fun x => R.mulK (R.chi (QPhase.mkFrac (vecDot hp b x).val p hp)) (ampPair x a))

def weylExpectLift {K M : Type} (R : MomentRing K M) {p ℓ m : Nat} (hp : p > 0)
    (A : Fin m → Vec p ℓ) (d : Vec p m)
    (ampPair : Vec p ℓ → Vec p ℓ → K)
    (a1 : Vec p ℓ) (aAnc : Vec p m) (b1 : Vec p ℓ) (bAnc : Vec p m) : K :=
  if ∀ j : Fin m, aAnc j = linearAnc hp A a1 j then
    sumK R (allVecs p ℓ) (fun x =>
      R.mulK (R.chi (QPhase.mkFrac ((vecDot hp b1 x).val + (vecDot hp bAnc (affineAnc hp A d x)).val) p hp))
             (ampPair x a1))
  else R.zeroK

/-! ## Standalone Theorem Statements (`T1a`–`T6c` + Master Conjunction) -/

def T1aStmt : Prop :=
  ∀ {p ℓ K : Nat} (hp : IsPrime p), p - 1 ≤ K →
    ∀ {f : Vec p ℓ → QPhase}, InDiagClifford p ℓ hp.pos K f →
      InDiagClifford p ℓ hp.pos (K - (p - 1)) (fun x => QPhase.nsmul p (f x))

def T1bStmt : Prop :=
  ∀ {p ℓ K : Nat} (hp : IsPrime p), p - 1 ≤ K →
    ∀ (v : Vec p ℓ) {f : Vec p ℓ → QPhase}, InDiagClifford p ℓ hp.pos K f →
      InDiagClifford p ℓ hp.pos (K - (p - 1)) (orbitSum hp.pos v f)

def T1cStmt : Prop :=
  ∀ {p ℓ K : Nat} (hp : IsPrime p), ℓ ≥ 1 → (p - 1) * (ℓ - 1) ≤ K →
    ∀ (w : Vec p ℓ) (j0 : Fin ℓ), (w j0).val ≠ 0 →
    ∀ {f : Vec p ℓ → QPhase}, InDiagClifford p ℓ hp.pos K f →
      InDiagClifford p 1 hp.pos (K - (p - 1) * (ℓ - 1)) (radonTransform hp.pos w f)

def T1dStmt : Prop :=
  ∀ {p ℓ L : Nat} (hp : IsPrime p), ℓ ≥ 1 →
    ∀ {φ : Vec p ℓ → QPhase}, InDiagClifford p ℓ hp.pos L φ →
      ∃ tilde_φ : Vec p ℓ → QPhase,
        InDiagClifford p ℓ hp.pos (L + (p - 1) * (ℓ - 1)) tilde_φ ∧
        ∀ x : Vec p ℓ, QPhase.EqMod1 (QPhase.nsmul (p ^ (ℓ - 1)) (tilde_φ x)) (φ x - φ (vecZero p ℓ hp.pos))

def T2aStmt : Prop :=
  ∀ {p ℓ : Nat} (hp : IsPrime p), ℓ ≥ 1 →
    ∀ (tilde_φ : Vec p ℓ → QPhase) (x : Vec p ℓ),
      QPhase.EqMod1
        (QPhase.sumList (projDirs p ℓ) (fun w => radonTransform hp.pos w tilde_φ (fun _ => vecDot hp.pos w x)))
        (QPhase.nsmul (p ^ (ℓ - 1)) (tilde_φ x) +
         QPhase.nsmul ((p ^ (ℓ - 1) - 1) / (p - 1)) (QPhase.sumList (allVecs p ℓ) tilde_φ))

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

def T3aStmt : Prop :=
  ∀ (ℓ : Nat), ℓ ≥ 2 →
    ∀ (c0 : QPhase) (f : Vec 2 ℓ → Vec 2 1 → QPhase),
      (∀ w ∈ projDirs 2 ℓ, InDiagClifford 2 1 (Nat.zero_lt_succ 1) ℓ (f w)) →
      (∀ x : Vec 2 ℓ,
        QPhase.EqMod1 (cczQubitPhase ℓ x)
          (c0 + QPhase.sumList (projDirs 2 ℓ) (fun w => f w (fun _ => vecDot (Nat.zero_lt_succ 1) w x)))) →
      ∀ u ∈ projDirs 2 ℓ,
        QPhase.EqMod1 (QPhase.nsmul (2 ^ (ℓ - 1)) (f u (fun _ => ⟨1, Nat.lt_succ_self 1⟩) - f u (fun _ => ⟨0, Nat.zero_lt_succ 1⟩)))
                      (QPhase.mkFrac 1 2 (Nat.zero_lt_succ 1)) ∧
        ¬ QPhase.EqMod1 (f u (fun _ => ⟨1, Nat.lt_succ_self 1⟩)) (f u (fun _ => ⟨0, Nat.zero_lt_succ 1⟩))

def T3bStmt : Prop :=
  ∀ {p : Nat} (hp : IsPrime p),
    ∃ (gens : List (OnSiteStabOp p 6 2 hp.pos)),
      gens.length = 6 ∧
      ∀ (K : Type) (R : PhaseRing K),
        let V6 : Vec p 6 → Prop := fun y =>
          (y ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 2)))⟩).val =
            ((y ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 4)⟩).val +
             (y ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 3))⟩).val) % p ∧
          (y ⟨4, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))))⟩).val =
            ((y ⟨0, Nat.zero_lt_succ 5⟩).val +
             (y ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 3))⟩).val) % p ∧
          (y ⟨5, Nat.lt_succ_self 5⟩).val =
            ((y ⟨0, Nat.zero_lt_succ 5⟩).val +
             (y ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 4)⟩).val) % p
        let ψ_ccz : Vec p 6 → K := fun y =>
          if V6 y then R.chi (cczPhase hp.pos (fun i => y ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 2))⟩)) else R.zero
        (∀ g ∈ gens, ∀ y : Vec p 6, g.act R ψ_ccz y = ψ_ccz y) ∧
        (∀ ψ : Vec p 6 → K,
          (∀ g ∈ gens, ∀ y : Vec p 6, g.act R ψ y = ψ y) →
          ∃ lam : K, ∀ y : Vec p 6, ψ y = R.mul lam (ψ_ccz y)) ∧
        (∃ g1 ∈ gens, ∃ g2 ∈ gens, ∃ (ψ_test : Vec p 6 → K) (y_test : Vec p 6),
          R.one ≠ R.zero →
          g1.act R (g2.act R ψ_test) y_test ≠ g2.act R (g1.act R ψ_test) y_test)

def T3cStmt : Prop :=
  ∀ {p : Nat} (hp : IsPrime p), p % 3 = 1 →
    ∃ (N : Fin 3 → Vec p 3) (f_std f_anc : Fin 3 → Vec p 1 → QPhase),
      (∀ i : Fin 3, InDiagClifford p 1 hp.pos 3 (f_std i)) ∧
      (∀ b : Fin 3, InDiagClifford p 1 hp.pos 3 (f_anc b)) ∧
      ∀ x : Vec p 3,
        QPhase.EqMod1 (cczPhase hp.pos x)
          (QPhase.sumList (List.finRange 3) (fun i => f_std i (fun _ => x i)) +
           QPhase.sumList (List.finRange 3) (fun b => f_anc b (fun _ => vecDot hp.pos (N b) x)))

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

def T3eStmt : Prop :=
  ∀ {p : Nat} (hp : IsPrime p),
    ∃ (N : Fin 4 → Vec p 3) (f_std : Fin 3 → Vec p 1 → QPhase) (f_anc : Fin 4 → Vec p 1 → QPhase),
      (∀ i : Fin 3, InDiagClifford p 1 hp.pos 3 (f_std i)) ∧
      (∀ b : Fin 4, InDiagClifford p 1 hp.pos 3 (f_anc b)) ∧
      ∀ x : Vec p 3,
        QPhase.EqMod1 (cczPhase hp.pos x)
          (QPhase.sumList (List.finRange 3) (fun i => f_std i (fun _ => x i)) +
           QPhase.sumList (List.finRange 4) (fun b => f_anc b (fun _ => vecDot hp.pos (N b) x)))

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

def T4Stmt : Prop :=
  ∀ {p : Nat} (hp : IsPrime p),
    InDiagClifford p 3 hp.pos (p + 1) (tqdTypeIPhase hp.pos) ∧
    ¬ InDiagClifford p 3 hp.pos p (tqdTypeIPhase hp.pos)

def T5aStmt : Prop :=
  ∀ {K : Type} (R : PhaseRing K) {p N k : Nat} (hp : IsPrime p),
    k ≤ p - 1 → ∀ (α : QPhase) (v : Vec p N) (f : Vec p N → QPhase),
      InDiagClifford p N hp.pos k f →
      (∀ (ψ : Vec p N → K) (y : Vec p N),
        xcOpPow R hp.pos α v f p ψ y = R.mul (R.chi (QPhase.nsmul p α + orbitSum hp.pos v f (vecZero p N hp.pos))) (ψ y)) ∧
      ((∃ (ψ : Vec p N → K) (y0 : Vec p N), ψ y0 ≠ R.zero ∧ (∀ y, xcOpAct R hp.pos α v f ψ y = ψ y)) →
        ∀ (φ : Vec p N → K) (y : Vec p N), xcOpPow R hp.pos α v f p φ y = φ y)

def T5bStmt : Prop :=
  ∀ {p ℓ k : Nat} (hp : IsPrime p), k ≤ p - 1 →
    ∀ (φ : Vec p ℓ → QPhase), InDiagClifford p ℓ hp.pos (k + 1) φ →
      ∃ (c0 : QPhase) (c : Fin ℓ → QPhase),
        (∀ i : Fin ℓ, QPhase.EqMod1 (QPhase.nsmul (p * p) (c i)) 0) ∧
        ∀ x : Vec p ℓ,
          QPhase.EqMod1
            (QPhase.nsmul p (φ x - (c0 + QPhase.sumList (List.finRange ℓ) (fun i => QPhase.nsmul (x i).val (c i)))))
            0

def T5cStmt : Prop :=
  ∀ {p N k : Nat} (hp : IsPrime p), k ≥ 1 → k ≤ p - 1 →
    ∀ (vg vh : Vec p N) (fg fh : Vec p N → QPhase),
      InDiagClifford p N hp.pos k fg → InDiagClifford p N hp.pos k fh →
      (∀ x y : Vec p N, QPhase.EqMod1 (orbitSum hp.pos vg fg x) (orbitSum hp.pos vg fg y)) ∧
      (InDiagClifford p N hp.pos (k - 1) (fun x => delta hp.pos vh fg x - delta hp.pos vg fh x)) ∧
      (QPhase.EqMod1 (delta hp.pos vh fg (vecZero p N hp.pos) - delta hp.pos vg fh (vecZero p N hp.pos)) 0 →
       ∀ (w x : Vec p N),
         QPhase.EqMod1 (orbitSum hp.pos w (fun y => delta hp.pos vh fg y - delta hp.pos vg fh y) x) 0)

def T5dStmt : Prop :=
  ∀ {p L : Nat} (hp : IsPrime p) (hL : L ≥ 2),
    let allOnes : Vec p L := fun _ => ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hp.1⟩
    (InDiagClifford p L hp.pos p (carrySegmentPhase hp.pos)) ∧
    (InDiagClifford p L hp.pos p (carryRingPhase hp.pos hL)) ∧
    (∀ x : Vec p L, QPhase.EqMod1 (orbitSum hp.pos allOnes (carryRingPhase hp.pos hL) x) 0) ∧
    (∀ x : Vec p L, QPhase.EqMod1 (orbitSum hp.pos allOnes (carrySegmentPhase hp.pos) x)
      (QPhase.mkFrac (((x ⟨L - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hL) Nat.zero_lt_one⟩).val : Int) -
        ((x ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hL⟩).val : Int)) p hp.pos)) ∧
    (∀ x0 : Fin p,
      ¬ QPhase.EqMod1 (QPhase.mkFrac (-((((x0.val + 1) % p : Nat) : Int)) - (-((x0.val : Int)))) p hp.pos) 0)

def T6aStmt : Prop :=
  ∀ {p ℓ : Nat} (hp : p > 0) (Φ_a Φ_b : Vec p ℓ → QPhase),
    QComplex.EqC (radonQGT hp Φ_a Φ_b) (QComplex.pureReal (unifCov hp Φ_a Φ_b))

def T6bStmt : Prop :=
  ∀ {p ℓ m : Nat} (hp : p > 0) (Φ : Fin m → Vec p ℓ → QPhase) (v : Fin m → QPhase),
    QPhase.Nonneg
      (QPhase.sumList (List.finRange m) (fun a =>
        QPhase.sumList (List.finRange m) (fun b =>
          QPhase.mul (QPhase.mul (v a) (v b)) (unifCov hp (Φ a) (Φ b)))))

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

def AllCliffordRadonTheoremsStmt : Prop :=
  T1aStmt ∧ T1bStmt ∧ T1cStmt ∧ T1dStmt ∧
  T2aStmt ∧ T2bStmt ∧ T2cStmt ∧
  T3aStmt ∧ T3bStmt ∧ T3cStmt ∧ T3dStmt ∧ T3eStmt ∧ T3fStmt ∧ T3gStmt ∧
  T4Stmt ∧
  T5aStmt ∧ T5bStmt ∧ T5cStmt ∧ T5dStmt ∧
  T6aStmt ∧ T6bStmt ∧ T6cStmt

/-! ## 23 Palomar Comparator Theorem Targets -/

theorem prove_t1a : T1aStmt := by sorry
theorem prove_t1b : T1bStmt := by sorry
theorem prove_t1c : T1cStmt := by sorry
theorem prove_t1d : T1dStmt := by sorry
theorem prove_t2a : T2aStmt := by sorry
theorem prove_t2b : T2bStmt := by sorry
theorem prove_t2c : T2cStmt := by sorry
theorem prove_t3a : T3aStmt := by sorry
theorem prove_t3b : T3bStmt := by sorry
theorem prove_t3c : T3cStmt := by sorry
theorem prove_t3d : T3dStmt := by sorry
theorem prove_t3e : T3eStmt := by sorry
theorem prove_t3f : T3fStmt := by sorry
theorem prove_t3g : T3gStmt := by sorry
theorem prove_t4  : T4Stmt  := by sorry
theorem prove_t5a : T5aStmt := by sorry
theorem prove_t5b : T5bStmt := by sorry
theorem prove_t5c : T5cStmt := by sorry
theorem prove_t5d : T5dStmt := by sorry
theorem prove_t6a : T6aStmt := by sorry
theorem prove_t6b : T6bStmt := by sorry
theorem prove_t6c : T6cStmt := by sorry
theorem prove_all_clifford_radon_theorems : AllCliffordRadonTheoremsStmt := by sorry

end

end CliffordRadon.Palomar
