// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

#![forbid(unsafe_code)]

//! Exact finite-field (`F_p`) & `Q / Z` verification engine for:
//! - Theorem 1: p-adic orbit-sum & hyperplane Radon level-drop
//! - Theorem 2: Conjecture B.5 Eq. (119) Radon reconstruction with exact ancilla count
//! - Theorem 3: Exact ancilla complexity & modulo-3 arithmetic phase transition for `CCZ_p`
//! - Theorem 4 & 5: Canonical Type-I TQD exact level `p + 1` and Else-Nayak carry saturation

use std::fmt;
use std::ops::{Add, Neg, Sub};

/// Exact rational phase in `Q / Z`, canonically normalized to `[0, 1)` with `den > 0`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct QPhase {
    pub num: i128,
    pub den: i128,
}

fn gcd_i128(mut a: i128, mut b: i128) -> i128 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    if a == 0 { 1 } else { a }
}

impl QPhase {
    pub const ZERO: QPhase = QPhase { num: 0, den: 1 };

    pub fn new(num: i128, den: i128) -> Self {
        assert!(den > 0, "denominator must be positive");
        let n = num.rem_euclid(den);
        let g = gcd_i128(n, den);
        Self { num: n / g, den: den / g }
    }

    pub fn mul_int(self, k: i128) -> Self {
        Self::new(self.num * k, self.den)
    }

    pub fn div_nat(self, m: i128) -> Self {
        assert!(m > 0);
        Self::new(self.num, self.den * m)
    }

    pub fn is_zero(self) -> bool {
        self.num == 0
    }
}

impl Add for QPhase {
    type Output = Self;
    fn add(self, other: Self) -> Self {
        Self::new(self.num * other.den + other.num * self.den, self.den * other.den)
    }
}

impl Sub for QPhase {
    type Output = Self;
    fn sub(self, other: Self) -> Self {
        Self::new(self.num * other.den - other.num * self.den, self.den * other.den)
    }
}

impl Neg for QPhase {
    type Output = Self;
    fn neg(self) -> Self {
        Self::new(-self.num, self.den)
    }
}

impl fmt::Display for QPhase {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}/{}", self.num, self.den)
    }
}

pub fn is_prime(p: usize) -> bool {
    if p < 2 {
        return false;
    }
    let mut d = 2usize;
    while d * d <= p {
        if p.is_multiple_of(d) {
            return false;
        }
        d += 1;
    }
    true
}

pub fn mod_pow(mut base: usize, mut exp: usize, modulus: usize) -> usize {
    let mut acc = 1usize % modulus;
    base %= modulus;
    while exp > 0 {
        if exp & 1 == 1 {
            acc = (acc * base) % modulus;
        }
        base = (base * base) % modulus;
        exp >>= 1;
    }
    acc
}

pub fn mod_inv(a: usize, p: usize) -> usize {
    let a = a % p;
    assert!(a != 0, "cannot invert 0 mod p");
    mod_pow(a, p - 2, p)
}

pub fn pow_usize(base: usize, exp: usize) -> usize {
    let mut r = 1usize;
    for _ in 0..exp {
        r *= base;
    }
    r
}

/// Decode index `idx ∈ [0, p^ell)` into base-`p` vector of length `ell`.
pub fn decode_vec(mut idx: usize, p: usize, ell: usize) -> Vec<usize> {
    let mut v = vec![0usize; ell];
    for item in v.iter_mut() {
        *item = idx % p;
        idx /= p;
    }
    v
}

/// Encode base-`p` vector of length `ell` into index `idx ∈ [0, p^ell)`.
pub fn encode_vec(v: &[usize], p: usize) -> usize {
    let mut idx = 0usize;
    let mut mult = 1usize;
    for &c in v {
        idx += (c % p) * mult;
        mult *= p;
    }
    idx
}

pub fn vec_add(a: &[usize], b: &[usize], p: usize) -> Vec<usize> {
    a.iter().zip(b.iter()).map(|(&x, &y)| (x + y) % p).collect()
}

pub fn vec_dot(a: &[usize], b: &[usize], p: usize) -> usize {
    a.iter().zip(b.iter()).map(|(&x, &y)| x * y).sum::<usize>() % p
}

/// Compute discrete difference `(Delta_v f)(x) = f(x + v) - f(x) (mod 1)`.
pub fn discrete_delta(f: &[QPhase], v: &[usize], p: usize, ell: usize) -> Vec<QPhase> {
    let n = f.len();
    let mut out = vec![QPhase::ZERO; n];
    for idx in 0..n {
        let x = decode_vec(idx, p, ell);
        let xv = vec_add(&x, v, p);
        let j = encode_vec(&xv, p);
        out[idx] = f[j].sub(f[idx]);
    }
    out
}

/// Check if `f` is constant mod 1 (`InDiagClifford 0`).
pub fn is_constant(f: &[QPhase]) -> bool {
    if f.is_empty() {
        return true;
    }
    let f0 = f[0];
    f.iter().all(|&q| q == f0)
}

/// Exact diagonal Clifford level `L` of `f : Z_p^ell -> Q / Z` using basis-shift sufficiency.
/// Returns `0` for constant phases, `k` for `f ∈ C_d^{(k), ell} \ C_d^{(k-1), ell}`.
pub fn exact_clifford_level(f: &[QPhase], p: usize, ell: usize) -> usize {
    if is_constant(f) {
        return 0;
    }
    let mut basis = Vec::with_capacity(ell);
    for i in 0..ell {
        let mut e = vec![0usize; ell];
        e[i] = 1 % p;
        basis.push(e);
    }
    // BFS/DFS over basis differences up to level ceiling `p * ell + 4`.
    let mut frontier: Vec<Vec<QPhase>> = vec![f.to_vec()];
    for lvl in 1..=(p * ell + 8) {
        let mut next = Vec::new();
        let mut all_const = true;
        for g in &frontier {
            for e in &basis {
                let dg = discrete_delta(g, e, p, ell);
                if !is_constant(&dg) {
                    all_const = false;
                    next.push(dg);
                }
            }
        }
        if all_const {
            return lvl;
        }
        // Deduplicate frontier to keep search tiny and exact.
        next.sort_by_key(|v| v.iter().map(|q| (q.num, q.den)).collect::<Vec<_>>());
        next.dedup();
        frontier = next;
    }
    panic!("function did not terminate within Clifford hierarchy bound");
}

/// Enumerate all canonical projective directions `P^{ell-1}(F_p)` (first nonzero entry = 1).
pub fn projective_dirs(p: usize, ell: usize) -> Vec<Vec<usize>> {
    let total = pow_usize(p, ell);
    let mut dirs = Vec::new();
    for idx in 1..total {
        let v = decode_vec(idx, p, ell);
        if let Some(&first) = v.iter().find(|&&c| c != 0) {
            if first == 1 {
                dirs.push(v);
            }
        }
    }
    dirs
}

/// Exact binomial coefficient `C(n, k)` for small `n, k`.
pub fn binom(n: usize, k: usize) -> i128 {
    if k > n {
        return 0;
    }
    let k = k.min(n - k);
    let mut num = 1i128;
    for i in 0..k {
        num = num * ((n - i) as i128) / ((i + 1) as i128);
    }
    num
}

/// Compute `tilde_phi` satisfying `p^(ell-1) * tilde_phi(x) ≡ phi(x) - phi(0) (mod 1)`
/// via the exact Newton-binomial expansion (Theorem 1d, CGK Lift).
pub fn cgk_lift(phi: &[QPhase], p: usize, ell: usize) -> Vec<QPhase> {
    let total = pow_usize(p, ell);
    assert_eq!(phi.len(), total);
    let p_pow = pow_usize(p, ell - 1) as i128;
    // Precompute multi-differences `multiDelta(a, phi)(0)` for all `a ∈ Z_p^ell`.
    let mut coeffs = vec![QPhase::ZERO; total];
    for (a_idx, coeff_slot) in coeffs.iter_mut().enumerate().skip(1) {
        let a = decode_vec(a_idx, p, ell);
        let mut cur = phi.to_vec();
        for (coord, &deg) in a.iter().enumerate() {
            let mut e = vec![0usize; ell];
            e[coord] = 1 % p;
            for _ in 0..deg {
                cur = discrete_delta(&cur, &e, p, ell);
            }
        }
        // Divide coefficient by `p^(ell - 1)` directly in `Q / Z`!
        *coeff_slot = cur[0].div_nat(p_pow);
    }
    let mut tilde = vec![QPhase::ZERO; total];
    for (x_idx, tilde_slot) in tilde.iter_mut().enumerate() {
        let x = decode_vec(x_idx, p, ell);
        let mut acc = QPhase::ZERO;
        for (a_idx, &ca) in coeffs.iter().enumerate().skip(1) {
            if ca.is_zero() {
                continue;
            }
            let a = decode_vec(a_idx, p, ell);
            let mut bp = 1i128;
            for j in 0..ell {
                bp *= binom(x[j], a[j]);
                if bp == 0 {
                    break;
                }
            }
            if bp != 0 {
                acc = acc + ca.mul_int(bp);
            }
        }
        *tilde_slot = acc;
    }
    tilde
}

/// Constructive Eq. (119) Radon decomposition for ANY `phi : Z_p^ell -> Q / Z`!
/// Returns `(dirs, gates)` where `gates[d]` is the single-qudit phase `f_{w_d} : Z_p -> Q / Z`.
pub fn radon_decompose_eq119(phi: &[QPhase], p: usize, ell: usize) -> (Vec<Vec<usize>>, Vec<Vec<QPhase>>) {
    let total = pow_usize(p, ell);
    let tilde = cgk_lift(phi, p, ell);
    let dirs = projective_dirs(p, ell);
    let c_ortho = if ell == 1 {
        0i128
    } else {
        ((pow_usize(p, ell - 1) - 1) / (p - 1)) as i128
    };
    let sum_tilde = tilde.iter().fold(QPhase::ZERO, |acc, &q| acc.add(q));
    let c_corr = phi[0].sub(sum_tilde.mul_int(c_ortho));
    let mut gates = Vec::with_capacity(dirs.len());
    for (d_idx, w) in dirs.iter().enumerate() {
        let mut fw = vec![QPhase::ZERO; p];
        for (y_idx, &ty) in tilde.iter().enumerate().take(total) {
            let y = decode_vec(y_idx, p, ell);
            let u = vec_dot(w, &y, p);
            fw[u] = fw[u].add(ty);
        }
        if d_idx == 0 {
            for q in &mut fw {
                *q = q.add(c_corr);
            }
        }
        gates.push(fw);
    }
    (dirs, gates)
}

/// Find a primitive cube root of unity `omega ∈ {2..p-1}` with `omega^2 + omega + 1 ≡ 0 (mod p)`.
pub fn find_cube_root_of_unity(p: usize) -> Option<usize> {
    if !is_prime(p) || p % 3 != 1 {
        return None;
    }
    (2..p).find(|&w| (w * w + w + 1) % p == 0)
}

/// Verify the exact 3-ancilla DFT-3 decomposition of `CCZ_p` for `p ≡ 1 (mod 3)` (Theorem 3c).
pub fn verify_dft3_collapse(p: usize) -> Result<(usize, usize, usize), String> {
    let w = find_cube_root_of_unity(p).ok_or_else(|| format!("no cube root of unity mod {p}"))?;
    let w2 = (w * w) % p;
    let inv18 = mod_inv(18, p) as i128;
    let p_i = p as i128;
    let f_std = |u: usize| -> QPhase {
        let ui = u as i128;
        QPhase::new(-3 * inv18 * ui * ui * ui, p_i)
    };
    let f_anc = |u: usize| -> QPhase {
        let ui = u as i128;
        QPhase::new(inv18 * ui * ui * ui, p_i)
    };
    // Verify single-qudit gates lie in C_d^{(3), 1}.
    let std_tbl: Vec<QPhase> = (0..p).map(f_std).collect();
    let anc_tbl: Vec<QPhase> = (0..p).map(f_anc).collect();
    let lvl_std = exact_clifford_level(&std_tbl, p, 1);
    let lvl_anc = exact_clifford_level(&anc_tbl, p, 1);
    if lvl_std > 3 || lvl_anc > 3 {
        return Err(format!("gate level exceeded 3: std={lvl_std}, anc={lvl_anc}"));
    }
    // Check all p^3 inputs (x, y, z) ∈ F_p^3!
    for x in 0..p {
        for y in 0..p {
            for z in 0..p {
                let target = QPhase::new((x * y * z) as i128, p_i);
                let l0 = (x + y + z) % p;
                let l1 = (x + w * y + w2 * z) % p;
                let l2 = (x + w2 * y + w * z) % p;
                let recon = f_std(x)
                    .add(f_std(y))
                    .add(f_std(z))
                    .add(f_anc(l0))
                    .add(f_anc(l1))
                    .add(f_anc(l2));
                if recon != target {
                    return Err(format!("mismatch at ({x},{y},{z}) mod {p}: got {recon} != {target}"));
                }
            }
        }
    }
    Ok((w, lvl_std, lvl_anc))
}

/// Check exact 7-equation cubic annihilator feasibility for `r` ancillas over `F_p` via exact linear algebra.
/// Returns `true` iff there exists an `r`-tuple of projective directions `N_1..N_r` (with none proportional
/// to standard basis vectors) and weights `lambda_1..lambda_r ∈ F_p` solving the 7 mixed cubic equations:
/// `sum lambda_m a_m b_m c_m = 1` and the 6 mixed `a^2 b, a b^2, a^2 c, a c^2, b^2 c, b c^2` sums = 0.
pub fn check_ccz_3ancilla_solvable_exhaustive(p: usize) -> bool {
    assert!(is_prime(p));
    // All candidate ancilla directions with a_m, b_m, c_m all nonzero (Theorem 3d proof shows any zero kills a term).
    // Normalize each direction to `(1, u, v)` with `u, v ∈ {1..p-1}`.
    let mut dirs: Vec<(usize, usize)> = Vec::new();
    for u in 1..p {
        for v in 1..p {
            dirs.push((u, v));
        }
    }
    let m = dirs.len();
    // For each triple `(d0, d1, d2)` with `i < j < k`, solve the 7x3 linear system over `F_p`!
    for i in 0..m {
        let (u0, v0) = dirs[i];
        for j in (i + 1)..m {
            let (u1, v1) = dirs[j];
            // Check 2x2 submatrix on (u, u^2) and (v, v^2) fast-path!
            for &(u2, v2) in dirs.iter().skip(j + 1) {
                // 7x4 augmented matrix over F_p for `(mu0, mu1, mu2)`:
                let rows: [[usize; 4]; 7] = [
                    [u0, u1, u2, 0],
                    [(u0 * u0) % p, (u1 * u1) % p, (u2 * u2) % p, 0],
                    [v0, v1, v2, 0],
                    [(v0 * v0) % p, (v1 * v1) % p, (v2 * v2) % p, 0],
                    [(u0 * v0) % p, (u1 * v1) % p, (u2 * v2) % p, 1],
                    [(u0 * u0 * v0) % p, (u1 * u1 * v1) % p, (u2 * u2 * v2) % p, 0],
                    [(u0 * v0 * v0) % p, (u1 * v1 * v1) % p, (u2 * v2 * v2) % p, 0],
                ];
                if has_fp_solution(&rows, p) {
                    return true;
                }
            }
        }
    }
    false
}

/// Exact Gaussian elimination over `F_p` for an `R x 4` augmented system `A x = b` (`x ∈ F_p^3`).
pub fn has_fp_solution(rows_in: &[[usize; 4]], p: usize) -> bool {
    let mut mat: Vec<[usize; 4]> = rows_in.to_vec();
    let n_rows = mat.len();
    let mut pivot_row = 0usize;
    for col in 0..3 {
        let Some(found) = (pivot_row..n_rows).find(|&r| !mat[r][col].is_multiple_of(p)) else {
            continue;
        };
        mat.swap(pivot_row, found);
        let inv = mod_inv(mat[pivot_row][col], p);
        for val in &mut mat[pivot_row] {
            *val = (*val * inv) % p;
        }
        let piv_vals = mat[pivot_row];
        for (r, row) in mat.iter_mut().enumerate() {
            if r != pivot_row && row[col] != 0 {
                let factor = row[col];
                for (entry, &piv_entry) in row.iter_mut().zip(piv_vals.iter()).skip(col) {
                    let sub = (factor * piv_entry) % p;
                    *entry = (*entry + p - sub) % p;
                }
            }
        }
        pivot_row += 1;
    }
    // System is consistent iff no row has `[0, 0, 0 | nonzero]`.
    for row in &mat {
        if row[0] == 0 && row[1] == 0 && row[2] == 0 && row[3] != 0 {
            return false;
        }
    }
    true
}

/// Verify the exact 4-ancilla binary Walsh-Radon decomposition of `CCZ_2` over `Z / 8Z` (Theorem 3e, p=2).
pub fn verify_p2_4ancilla_radon() -> Result<(), String> {
    let f_pos = |u: usize| -> QPhase { QPhase::new(u as i128, 8) };
    let f_neg = |u: usize| -> QPhase { QPhase::new(-(u as i128), 8) };
    let pos_tbl: Vec<QPhase> = (0..2).map(f_pos).collect();
    let neg_tbl: Vec<QPhase> = (0..2).map(f_neg).collect();
    if exact_clifford_level(&pos_tbl, 2, 1) > 3 || exact_clifford_level(&neg_tbl, 2, 1) > 3 {
        return Err("p=2 4-ancilla gate level exceeded 3".to_string());
    }
    for x in 0..2 {
        for y in 0..2 {
            for z in 0..2 {
                let target = QPhase::new((x * y * z) as i128, 2);
                let recon = f_pos(x)
                    .add(f_pos(y))
                    .add(f_pos(z))
                    .add(f_neg((x + y) % 2))
                    .add(f_neg((x + z) % 2))
                    .add(f_neg((y + z) % 2))
                    .add(f_pos((x + y + z) % 2));
                if recon != target {
                    return Err(format!("p=2 4-ancilla mismatch at ({x},{y},{z})"));
                }
            }
        }
    }
    Ok(())
}

/// Verify the exact 4-ancilla ternary cubic inclusion-exclusion of `CCZ_3` over `Z / 9Z` (Theorem 3e, p=3):
/// `xyz / 3 == (1/9) * [-x^3 - y^3 - z^3 + (x+y)^3 + (x+z)^3 + (y+z)^3 - (x+y+z)^3] (mod 1)`.
pub fn verify_p3_4ancilla_cubic() -> Result<(), String> {
    let f_pos = |u: usize| -> QPhase {
        let ui = u as i128;
        QPhase::new(ui * ui * ui, 9)
    };
    let f_neg = |u: usize| -> QPhase {
        let ui = u as i128;
        QPhase::new(-(ui * ui * ui), 9)
    };
    let pos_tbl: Vec<QPhase> = (0..3).map(f_pos).collect();
    let neg_tbl: Vec<QPhase> = (0..3).map(f_neg).collect();
    if exact_clifford_level(&pos_tbl, 3, 1) != 3 || exact_clifford_level(&neg_tbl, 3, 1) != 3 {
        return Err("p=3 4-ancilla cubic gate must have exact level 3".to_string());
    }
    for x in 0..3 {
        for y in 0..3 {
            for z in 0..3 {
                let target = QPhase::new((x * y * z) as i128, 3);
                let recon = f_neg(x)
                    .add(f_neg(y))
                    .add(f_neg(z))
                    .add(f_pos((x + y) % 3))
                    .add(f_pos((x + z) % 3))
                    .add(f_pos((y + z) % 3))
                    .add(f_neg((x + y + z) % 3));
                if recon != target {
                    return Err(format!("p=3 4-ancilla mismatch at ({x},{y},{z}): got {recon} != {target}"));
                }
            }
        }
    }
    Ok(())
}

/// Verify the 4-ancilla exact symmetric decomposition of `CCZ_p` for EVERY prime `p ≥ 5`:
/// `(x+y+z)^3 + (x-y-z)^3 - (x+y-z)^3 - (x-y+z)^3 = 24 x y z` (4 ancillas, ZERO standard gates).
pub fn verify_4ancilla_polarization(p: usize) -> Result<(), String> {
    assert!(is_prime(p) && p >= 5);
    let inv24 = mod_inv(24, p) as i128;
    let p_i = p as i128;
    let f_plus = |u: usize| -> QPhase {
        let ui = u as i128;
        QPhase::new(inv24 * ui * ui * ui, p_i)
    };
    let f_minus = |u: usize| -> QPhase {
        let ui = u as i128;
        QPhase::new(-inv24 * ui * ui * ui, p_i)
    };
    for x in 0..p {
        for y in 0..p {
            for z in 0..p {
                let target = QPhase::new((x * y * z) as i128, p_i);
                let l0 = (x + y + z) % p;
                let l1 = (x + p - y + p - z) % p;
                let l2 = (x + y + p - z) % p;
                let l3 = (x + p - y + z) % p;
                let recon = f_plus(l0).add(f_plus(l1)).add(f_minus(l2)).add(f_minus(l3));
                if recon != target {
                    return Err(format!("4-ancilla polarization failed at ({x},{y},{z}) mod {p}"));
                }
            }
        }
    }
    Ok(())
}

/// Canonical Type-I TQD tetrahedron phase `phi_{omega_I}(a, b, c) = a * floor((b + c) / p) / p`.
pub fn tqd_type1_phase(p: usize) -> Vec<QPhase> {
    let total = pow_usize(p, 3);
    let mut out = vec![QPhase::ZERO; total];
    for (idx, slot) in out.iter_mut().enumerate() {
        let x = decode_vec(idx, p, 3);
        let carry = (x[1] + x[2]) / p;
        *slot = QPhase::new((x[0] * carry) as i128, p as i128);
    }
    out
}

/// 1D carry edge phase `theta(x, y) = 1/p if x > y else 0`.
pub fn carry_edge(x: usize, y: usize, p: usize) -> QPhase {
    if x > y {
        QPhase::new(1, p as i128)
    } else {
        QPhase::ZERO
    }
}

/// Verify Theorem 5d: exact `k = p` carry symmetry on ring vs open segment of length `L`.
pub fn verify_carry_spt(p: usize, len: usize) -> Result<(usize, usize), String> {
    let total = pow_usize(p, len);
    let mut seg = vec![QPhase::ZERO; total];
    let mut ring = vec![QPhase::ZERO; total];
    for idx in 0..total {
        let x = decode_vec(idx, p, len);
        let mut s = QPhase::ZERO;
        for i in 0..(len - 1) {
            s = s.add(carry_edge(x[i], x[i + 1], p));
        }
        seg[idx] = s;
        ring[idx] = s.add(carry_edge(x[len - 1], x[0], p));
    }
    let lvl_seg = exact_clifford_level(&seg, p, len);
    let lvl_ring = exact_clifford_level(&ring, p, len);
    let expected_ring_lvl = if len == 2 { p - 1 } else { p };
    if lvl_seg != p || lvl_ring != expected_ring_lvl {
        return Err(format!(
            "carry levels for (p={p}, L={len}): expected seg={p}, ring={expected_ring_lvl}; got seg={lvl_seg}, ring={lvl_ring}"
        ));
    }
    // Check orbit sums under all-ones shift!
    for idx in 0..total {
        let x = decode_vec(idx, p, len);
        let mut orb_ring = QPhase::ZERO;
        let mut orb_seg = QPhase::ZERO;
        for r in 0..p {
            let xr: Vec<usize> = x.iter().map(|&c| (c + r) % p).collect();
            let j = encode_vec(&xr, p);
            orb_ring = orb_ring.add(ring[j]);
            orb_seg = orb_seg.add(seg[j]);
        }
        if !orb_ring.is_zero() {
            return Err(format!("ring orbit sum nonzero at {x:?}: {orb_ring}"));
        }
        let expected_seg = QPhase::new((x[len - 1] as i128) - (x[0] as i128), p as i128);
        if orb_seg != expected_seg {
            return Err(format!("segment orbit sum mismatch at {x:?}: {orb_seg} != {expected_seg}"));
        }
    }
    Ok((lvl_seg, lvl_ring))
}

/// Deterministic SplitMix64 PRNG for reproducible property tests.
pub struct SplitMix64(pub u64);

impl SplitMix64 {
    pub fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_t1_t2_radon_universality_exact() {
        for &(p, ell) in &[(2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (5, 2)] {
            let total = pow_usize(p, ell);
            // CCZ-like product phase `x_0 * ... * x_{ell-1} / p`
            let mut phi = vec![QPhase::ZERO; total];
            for (idx, slot) in phi.iter_mut().enumerate() {
                let x = decode_vec(idx, p, ell);
                let prod: usize = x.iter().product();
                *slot = QPhase::new(prod as i128, p as i128);
            }
            let lvl = exact_clifford_level(&phi, p, ell);
            let (dirs, gates) = radon_decompose_eq119(&phi, p, ell);
            let expected_dirs = (pow_usize(p, ell) - 1) / (p - 1);
            assert_eq!(dirs.len(), expected_dirs);
            for fw in &gates {
                assert!(exact_clifford_level(fw, p, 1) <= lvl);
            }
            for (idx, &target) in phi.iter().enumerate() {
                let x = decode_vec(idx, p, ell);
                let mut acc = QPhase::ZERO;
                for (w, fw) in dirs.iter().zip(gates.iter()) {
                    acc = acc + fw[vec_dot(w, &x, p)];
                }
                assert_eq!(acc, target, "Eq.119 mismatch for p={p}, ell={ell}, x={x:?}");
            }
        }
    }

    #[test]
    fn test_t3_modulo3_phase_transition() {
        // Positive branch: p ≡ 1 (mod 3) => r_ab(CCZ_p) = 3 via DFT-3!
        for &p in &[7usize, 13, 19, 31, 37] {
            let (w, ls, la) = verify_dft3_collapse(p).expect("DFT-3 collapse must succeed");
            assert!((w * w + w + 1) % p == 0);
            assert_eq!(ls, 3);
            assert_eq!(la, 3);
        }
        // Negative branch: p = 3 and p ≡ 2 (mod 3) => exhaustive 3-ancilla search finds ZERO solutions!
        for &p in &[2usize, 3, 5, 11] {
            assert!(
                !check_ccz_3ancilla_solvable_exhaustive(p),
                "3-ancilla decomposition must NOT exist for p={p}"
            );
        }
        // Positive confirmation that exhaustive search DOES find 3-ancilla solution at p = 7!
        assert!(check_ccz_3ancilla_solvable_exhaustive(7));
        // Exact 4-ancilla upper-bound witnesses across ALL three regimes (Theorem 3e):
        verify_p2_4ancilla_radon().expect("p=2 4-ancilla Walsh-Radon must hold");
        verify_p3_4ancilla_cubic().expect("p=3 4-ancilla Z/9Z cubic inclusion-exclusion must hold");
        for &p in &[5usize, 7, 11, 13, 17, 19, 23] {
            verify_4ancilla_polarization(p).expect("4-ancilla polarization must hold");
        }
    }

    #[test]
    fn test_t4_tqd_canonical_exact_level() {
        for &p in &[2usize, 3, 5] {
            let phi = tqd_type1_phase(p);
            assert_eq!(exact_clifford_level(&phi, p, 3), p + 1);
            // Also verify Eq. (119) Radon decomposition preserves exact level p + 1!
            let (dirs, gates) = radon_decompose_eq119(&phi, p, 3);
            assert_eq!(dirs.len(), (pow_usize(p, 3) - 1) / (p - 1));
            for fw in &gates {
                assert!(exact_clifford_level(fw, p, 1) <= p + 1);
            }
            for (idx, &target) in phi.iter().enumerate() {
                let x = decode_vec(idx, p, 3);
                let mut acc = QPhase::ZERO;
                for (w, fw) in dirs.iter().zip(gates.iter()) {
                    acc = acc + fw[vec_dot(w, &x, p)];
                }
                assert_eq!(acc, target);
            }
        }
    }

    #[test]
    fn test_t5_carry_spt_saturation() {
        for &(p, len) in &[(2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (5, 2), (5, 3)] {
            let (ls, lr) = verify_carry_spt(p, len).expect("carry SPT saturation must hold");
            assert_eq!(ls, p);
            assert_eq!(lr, if len == 2 { p - 1 } else { p });
        }
    }

    #[test]
    fn test_1000_random_radon_property_cases() {
        let mut rng = SplitMix64(0xC11F_F0AD_2026_0001);
        for case_idx in 0..1000usize {
            let (p, ell) = match case_idx % 4 {
                0 => (2usize, 2usize),
                1 => (2, 3),
                2 => (3, 2),
                _ => (5, 2),
            };
            let total = pow_usize(p, ell);
            let max_den = (p * p) as i128;
            let phi: Vec<QPhase> = (0..total)
                .map(|_| QPhase::new((rng.next_u64() % (max_den as u64)) as i128, max_den))
                .collect();
            let lvl = exact_clifford_level(&phi, p, ell);
            // Property 1: p-scaling level drop (Theorem 1a)
            if lvl >= p - 1 {
                let p_phi: Vec<QPhase> = phi.iter().map(|q| q.mul_int(p as i128)).collect();
                assert!(exact_clifford_level(&p_phi, p, ell) <= lvl - (p - 1));
            }
            // Property 2: Eq. (119) Radon reconstruction (Theorem 2b)
            let (dirs, gates) = radon_decompose_eq119(&phi, p, ell);
            for fw in &gates {
                assert!(exact_clifford_level(fw, p, 1) <= lvl);
            }
            for (idx, &target) in phi.iter().enumerate() {
                let x = decode_vec(idx, p, ell);
                let mut acc = QPhase::ZERO;
                for (w, fw) in dirs.iter().zip(gates.iter()) {
                    acc = acc + fw[vec_dot(w, &x, p)];
                }
                assert_eq!(acc, target);
            }
        }
    }
}
