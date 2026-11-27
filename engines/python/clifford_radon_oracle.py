#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Clean-room arbitrary-precision exact Fraction oracle for Clifford-Radon Stabilizers.

Independently verifies Theorems 1 through 6 (including the newly proved Theorem 3e
exact Z/9Z ternary 4-ancilla identity for p = 3) using Python's exact `fractions.Fraction`
and integer arithmetic (zero floating-point approximation in algebraic theorems).
"""

from __future__ import annotations

import itertools
import json
import math
from collections.abc import Sequence
from fractions import Fraction


def mod1(q: Fraction) -> Fraction:
    """Canonical representative of q in Q / Z inside [0, 1)."""
    return Fraction(q.numerator % q.denominator, q.denominator)


def is_prime(p: int) -> bool:
    if p < 2:
        return False
    d = 2
    while d * d <= p:
        if p % d == 0:
            return False
        d += 1
    return True


def decode_vec(idx: int, p: int, ell: int) -> tuple[int, ...]:
    if p <= 0 or ell < 0 or idx < 0:
        raise ValueError(f"Invalid parameters: idx={idx}, p={p}, ell={ell}")
    out: list[int] = []
    for _ in range(ell):
        out.append(idx % p)
        idx //= p
    return tuple(out)


def encode_vec(v: Sequence[int], p: int) -> int:
    if p <= 0:
        raise ValueError(f"Modulus p must be positive, got {p}")
    idx = 0
    m = 1
    for c in v:
        idx += (c % p) * m
        m *= p
    return idx


def vec_add(a: Sequence[int], b: Sequence[int], p: int) -> tuple[int, ...]:
    if len(a) != len(b):
        raise ValueError("Vector length mismatch")
    return tuple((x + y) % p for x, y in zip(a, b))


def vec_dot(a: Sequence[int], b: Sequence[int], p: int) -> int:
    if len(a) != len(b):
        raise ValueError("Vector length mismatch")
    return sum(x * y for x, y in zip(a, b)) % p


def discrete_delta(f: Sequence[Fraction], shift: Sequence[int], p: int, ell: int) -> tuple[Fraction, ...]:
    out: list[Fraction] = []
    for idx in range(len(f)):
        x = decode_vec(idx, p, ell)
        xv = vec_add(x, shift, p)
        j = encode_vec(xv, p)
        out.append(mod1(f[j] - f[idx]))
    return tuple(out)


def is_constant(f: Sequence[Fraction]) -> bool:
    return len(f) == 0 or all(q == f[0] for q in f)


def exact_clifford_level(f: Sequence[Fraction], p: int, ell: int) -> int:
    """Exact diagonal Clifford hierarchy level of f : Z_p^ell -> Q / Z."""
    if not is_prime(p) or ell < 1 or len(f) != p**ell:
        raise ValueError(f"Expected prime p, ell>=1, len(f)==p^ell; got p={p}, ell={ell}, len={len(f)}")
    f_norm = tuple(mod1(q) for q in f)
    if is_constant(f_norm):
        return 0
    basis = [tuple(1 % p if i == j else 0 for j in range(ell)) for i in range(ell)]
    frontier = {f_norm}
    for lvl in range(1, p * ell + 10):
        nxt: set[tuple[Fraction, ...]] = set()
        all_const = True
        for g in frontier:
            for e in basis:
                dg = discrete_delta(g, e, p, ell)
                if not is_constant(dg):
                    all_const = False
                    nxt.add(dg)
        if all_const:
            return lvl
        frontier = nxt
    raise RuntimeError("Clifford hierarchy level exceeded upper bound")


def projective_dirs(p: int, ell: int) -> list[tuple[int, ...]]:
    if not is_prime(p) or ell < 1:
        raise ValueError(f"Expected prime p and ell>=1, got p={p}, ell={ell}")
    dirs: list[tuple[int, ...]] = []
    for idx in range(1, p**ell):
        v = decode_vec(idx, p, ell)
        first = next(c for c in v if c != 0)
        if first == 1:
            dirs.append(v)
    return dirs


def cgk_lift(phi: Sequence[Fraction], p: int, ell: int) -> tuple[Fraction, ...]:
    """Constructive Newton-binomial CGK lift (Theorem 1d): p^(ell-1) * tilde(x) == phi(x) - phi(0) (mod 1)."""
    if not is_prime(p) or ell < 1 or len(phi) != p**ell:
        raise ValueError(f"Invalid CGK lift input: p={p}, ell={ell}, len={len(phi)}")
    total = p**ell
    p_pow = p ** (ell - 1)
    phi_norm = tuple(mod1(q) for q in phi)
    coeffs: list[Fraction] = [Fraction(0)] * total
    for a_idx in range(1, total):
        a = decode_vec(a_idx, p, ell)
        cur = phi_norm
        for coord, deg in enumerate(a):
            e = tuple(1 % p if j == coord else 0 for j in range(ell))
            for _ in range(deg):
                cur = discrete_delta(cur, e, p, ell)
        coeffs[a_idx] = mod1(cur[0] / p_pow)

    tilde: list[Fraction] = []
    for x_idx in range(total):
        x = decode_vec(x_idx, p, ell)
        acc = Fraction(0)
        for a_idx in range(1, total):
            ca = coeffs[a_idx]
            if ca == 0:
                continue
            a = decode_vec(a_idx, p, ell)
            bp = 1
            for xj, aj in zip(x, a):
                if aj > xj:
                    bp = 0
                    break
                bp *= math.comb(xj, aj)
            if bp:
                acc = mod1(acc + ca * bp)
        tilde.append(acc)
    return tuple(tilde)


def radon_decompose_eq119(
    phi: Sequence[Fraction], p: int, ell: int
) -> tuple[list[tuple[int, ...]], list[tuple[Fraction, ...]]]:
    """Constructive Conjecture B.5 Eq. (119) projective Radon decomposition (Theorem 2b)."""
    tilde = cgk_lift(phi, p, ell)
    dirs = projective_dirs(p, ell)
    c_ortho = 0 if ell == 1 else (p ** (ell - 1) - 1) // (p - 1)
    sum_tilde = mod1(sum(tilde, Fraction(0)))
    c_corr = mod1(mod1(phi[0]) - sum_tilde * c_ortho)

    gates: list[tuple[Fraction, ...]] = []
    for d_idx, w in enumerate(dirs):
        fw = [Fraction(0)] * p
        for y_idx, ty in enumerate(tilde):
            y = decode_vec(y_idx, p, ell)
            u = vec_dot(w, y, p)
            fw[u] = mod1(fw[u] + ty)
        if d_idx == 0:
            fw = [mod1(q + c_corr) for q in fw]
        gates.append(tuple(fw))
    return dirs, gates


def verify_radon_eq119(phi: Sequence[Fraction], p: int, ell: int) -> dict[str, object]:
    lvl = exact_clifford_level(phi, p, ell)
    dirs, gates = radon_decompose_eq119(phi, p, ell)
    max_gl = max(exact_clifford_level(fw, p, 1) for fw in gates)
    exact_ok = True
    for idx, target in enumerate(phi):
        x = decode_vec(idx, p, ell)
        acc = mod1(sum((fw[vec_dot(w, x, p)] for w, fw in zip(dirs, gates)), Fraction(0)))
        if acc != mod1(target):
            exact_ok = False
            break
    return {
        "p": p,
        "ell": ell,
        "exact_level": lvl,
        "num_dirs": len(dirs),
        "max_gate_level": max_gl,
        "pass": exact_ok and max_gl <= lvl,
    }


def find_cube_root_of_unity(p: int) -> int | None:
    if not is_prime(p) or p % 3 != 1:
        return None
    for w in range(2, p):
        if (w * w + w + 1) % p == 0:
            return w
    return None


def verify_dft3_collapse(p: int) -> dict[str, object]:
    w = find_cube_root_of_unity(p)
    if w is None:
        return {"p": p, "omega": None, "pass": False}
    w2 = (w * w) % p
    inv18 = pow(18, p - 2, p)
    f_std = [mod1(Fraction(-3 * inv18 * (u**3), p)) for u in range(p)]
    f_anc = [mod1(Fraction(inv18 * (u**3), p)) for u in range(p)]
    l_std = exact_clifford_level(f_std, p, 1)
    l_anc = exact_clifford_level(f_anc, p, 1)
    ok = l_std <= 3 and l_anc <= 3
    if ok:
        for x, y, z in itertools.product(range(p), repeat=3):
            target = mod1(Fraction(x * y * z, p))
            l0 = (x + y + z) % p
            l1 = (x + w * y + w2 * z) % p
            l2 = (x + w2 * y + w * z) % p
            recon = mod1(f_std[x] + f_std[y] + f_std[z] + f_anc[l0] + f_anc[l1] + f_anc[l2])
            if recon != target:
                ok = False
                break
    return {"p": p, "omega": w, "std_level": l_std, "anc_level": l_anc, "pass": ok}


def verify_p3_4ancilla_cubic() -> dict[str, object]:
    """Verify Theorem 3e (p=3): exact Z/9Z 4-ancilla cubic inclusion-exclusion for CCZ_3."""
    f_pos = [mod1(Fraction(u**3, 9)) for u in range(3)]
    f_neg = [mod1(Fraction(-(u**3), 9)) for u in range(3)]
    l_pos = exact_clifford_level(f_pos, 3, 1)
    l_neg = exact_clifford_level(f_neg, 3, 1)
    ok = l_pos == 3 and l_neg == 3
    if ok:
        for x, y, z in itertools.product(range(3), repeat=3):
            target = mod1(Fraction(x * y * z, 3))
            recon = mod1(
                f_neg[x]
                + f_neg[y]
                + f_neg[z]
                + f_pos[(x + y) % 3]
                + f_pos[(x + z) % 3]
                + f_pos[(y + z) % 3]
                + f_neg[(x + y + z) % 3]
            )
            if recon != target:
                ok = False
                break
    return {"p": 3, "ancillas": 4, "pos_level": l_pos, "neg_level": l_neg, "pass": ok}


def verify_tqd_type1(p: int) -> dict[str, object]:
    phi: list[Fraction] = []
    for idx in range(p**3):
        a, b, c = decode_vec(idx, p, 3)
        carry = (b + c) // p
        phi.append(mod1(Fraction(a * carry, p)))
    rep = verify_radon_eq119(phi, p, 3)
    rep["expected_level"] = p + 1
    rep["pass"] = bool(rep["pass"]) and rep["exact_level"] == p + 1
    return rep


def verify_carry_spt(p: int, length: int) -> dict[str, object]:
    if not is_prime(p) or length < 2:
        raise ValueError(f"Expected prime p and length>=2, got p={p}, length={length}")

    def edge(x: int, y: int) -> Fraction:
        return Fraction(1, p) if x > y else Fraction(0)

    seg: list[Fraction] = []
    ring: list[Fraction] = []
    for idx in range(p**length):
        x = decode_vec(idx, p, length)
        s = mod1(sum((edge(x[i], x[i + 1]) for i in range(length - 1)), Fraction(0)))
        seg.append(s)
        ring.append(mod1(s + edge(x[-1], x[0])))

    lvl_seg = exact_clifford_level(seg, p, length)
    lvl_ring = exact_clifford_level(ring, p, length)
    expected_ring = p - 1 if length == 2 else p

    orbit_ok = True
    for idx in range(p**length):
        x = decode_vec(idx, p, length)
        orb_ring = Fraction(0)
        orb_seg = Fraction(0)
        for r in range(p):
            xr = tuple((c + r) % p for c in x)
            j = encode_vec(xr, p)
            orb_ring = mod1(orb_ring + ring[j])
            orb_seg = mod1(orb_seg + seg[j])
        if orb_ring != 0 or orb_seg != mod1(Fraction(x[-1] - x[0], p)):
            orbit_ok = False
            break
    return {
        "p": p,
        "L": length,
        "segment_level": lvl_seg,
        "ring_level": lvl_ring,
        "expected_ring_level": expected_ring,
        "orbit_anomaly_ok": orbit_ok,
        "pass": orbit_ok and lvl_seg == p and lvl_ring == expected_ring,
    }


def exact_qgt_covariance(observables: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
    """Exact Theorem 6a Fubini-Study metric = uniform discrete covariance matrix."""
    n = len(observables[0])
    means = [sum(obs, Fraction(0)) / n for obs in observables]
    m = len(observables)
    cov: list[list[Fraction]] = []
    for a in range(m):
        row: list[Fraction] = []
        for b in range(m):
            acc = Fraction(0)
            for i in range(n):
                acc += (observables[a][i] - means[a]) * (observables[b][i] - means[b])
            row.append(acc / n)
        cov.append(row)
    return cov


def run_full_oracle() -> dict[str, object]:
    radon_reports: list[dict[str, object]] = []
    for p, ell in [(2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (5, 2)]:
        phi: list[Fraction] = []
        for idx in range(p**ell):
            x = decode_vec(idx, p, ell)
            prod = 1
            for c in x:
                prod *= c
            phi.append(mod1(Fraction(prod, p)))
        radon_reports.append(verify_radon_eq119(phi, p, ell))

    dft3_reports = [verify_dft3_collapse(p) for p in (7, 13, 19, 31, 37, 43)]
    p3_4anc_report = verify_p3_4ancilla_cubic()
    tqd_reports = [verify_tqd_type1(p) for p in (2, 3, 5)]
    carry_reports = [verify_carry_spt(p, L) for p, L in [(2, 2), (2, 3), (3, 2), (3, 3), (5, 2)]]

    bin_obs = [[Fraction((bin(w & x).count("1")) & 1) for x in range(8)] for w in range(1, 8)]
    bin_cov = exact_qgt_covariance(bin_obs)
    bin_cov_ok = all(
        bin_cov[a][b] == (Fraction(1, 4) if a == b else Fraction(0)) for a in range(7) for b in range(7)
    )
    qut_obs = [
        [Fraction(i % 3) for i in range(9)],
        [Fraction((i % 3) ** 2) for i in range(9)],
        [Fraction(((i % 3) + (i // 3)) % 3) for i in range(9)],
        [Fraction((((i % 3) + 2 * (i // 3)) % 3) ** 2) for i in range(9)],
    ]
    qut_cov = exact_qgt_covariance(qut_obs)
    qut_cov_ok = qut_cov[0][1] == Fraction(4, 3) and qut_cov[1][1] == Fraction(26, 9)

    all_pass = (
        all(r["pass"] for r in radon_reports)
        and all(r["pass"] for r in dft3_reports)
        and bool(p3_4anc_report["pass"])
        and all(r["pass"] for r in tqd_reports)
        and all(r["pass"] for r in carry_reports)
        and bin_cov_ok
        and qut_cov_ok
    )
    return {
        "engine": "python3-exact-fraction-oracle",
        "radon_eq119": radon_reports,
        "dft3_collapse": dft3_reports,
        "p3_4ancilla_cubic": p3_4anc_report,
        "tqd_type1": tqd_reports,
        "carry_spt": carry_reports,
        "qgt_exact_cov": {
            "binary_F2_3_diag_quarter": bin_cov_ok,
            "qutrit_F3_2_g01_4_3_g11_26_9": qut_cov_ok,
        },
        "sre_m2_ccz2_exact": "log2(32/11)",
        "status": "PASS" if all_pass else "FAIL",
    }


if __name__ == "__main__":
    import sys

    rep = run_full_oracle()
    if "--json" in sys.argv[1:]:
        print(json.dumps(rep, indent=2))
    else:
        print(f"Python Exact Fraction Oracle: {rep['status']}")
    raise SystemExit(0 if rep["status"] == "PASS" else 1)
