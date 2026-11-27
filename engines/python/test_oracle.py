# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Pytest + Hypothesis (1,000 derandomized cases) property-based, negative,
metamorphic, and regression tests for Clifford-Radon Stabilizers."""

from __future__ import annotations

from fractions import Fraction

import pytest
from clifford_radon_oracle import (
    cgk_lift,
    decode_vec,
    encode_vec,
    exact_clifford_level,
    exact_qgt_covariance,
    find_cube_root_of_unity,
    mod1,
    projective_dirs,
    radon_decompose_eq119,
    vec_add,
    vec_dot,
    verify_carry_spt,
    verify_dft3_collapse,
    verify_p3_4ancilla_cubic,
    verify_radon_eq119,
    verify_tqd_type1,
)
from hypothesis import given, settings
from hypothesis import strategies as st


@pytest.mark.parametrize("p,ell", [(2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (5, 2)])
def test_conjecture_b5_eq119_exact(p: int, ell: int) -> None:
    phi = []
    for idx in range(p**ell):
        x = decode_vec(idx, p, ell)
        prod = 1
        for c in x:
            prod *= c
        phi.append(mod1(Fraction(prod, p)))
    rep = verify_radon_eq119(phi, p, ell)
    assert rep["pass"] is True
    assert rep["num_dirs"] == (p**ell - 1) // (p - 1)


@pytest.mark.parametrize("p", [7, 13, 19, 31, 37, 43])
def test_dft3_collapse_positive_branch(p: int) -> None:
    rep = verify_dft3_collapse(p)
    assert rep["pass"] is True
    w = rep["omega"]
    assert isinstance(w, int) and (w * w + w + 1) % p == 0


@pytest.mark.parametrize("p", [2, 3, 5, 11, 17, 23, 29])
def test_dft3_negative_branch_no_cube_root(p: int) -> None:
    assert find_cube_root_of_unity(p) is None
    assert verify_dft3_collapse(p)["pass"] is False


def test_theorem_3e_p3_4ancilla_z9_cubic() -> None:
    rep = verify_p3_4ancilla_cubic()
    assert rep["pass"] is True
    assert rep["ancillas"] == 4
    assert rep["pos_level"] == 3 and rep["neg_level"] == 3


@pytest.mark.parametrize("p", [2, 3, 5])
def test_tqd_type1_exact_level_p_plus_1(p: int) -> None:
    rep = verify_tqd_type1(p)
    assert rep["pass"] is True
    assert rep["exact_level"] == p + 1


@pytest.mark.parametrize("p,L,exp_ring", [(2, 2, 1), (2, 3, 2), (3, 2, 2), (3, 3, 3), (5, 2, 4)])
def test_carry_spt_saturation_and_2gon_cancellation(p: int, L: int, exp_ring: int) -> None:
    rep = verify_carry_spt(p, L)
    assert rep["pass"] is True
    assert rep["segment_level"] == p
    assert rep["ring_level"] == exp_ring


def test_qgt_exact_covariance_symmetry_and_psd() -> None:
    obs = [
        [Fraction(i % 3) for i in range(9)],
        [Fraction((i % 3) ** 2) for i in range(9)],
        [Fraction(((i % 3) + (i // 3)) % 3) for i in range(9)],
    ]
    cov = exact_qgt_covariance(obs)
    # Exact analytical values for F_3^2 uniform covariance (catches missing mean-subtraction!):
    assert cov[0][0] == Fraction(2, 3)
    assert cov[0][1] == Fraction(4, 3)
    assert cov[1][1] == Fraction(26, 9)
    assert cov[0][2] == Fraction(0)
    # Metamorphic shift-invariance: adding any constant to observables leaves QGT invariant!
    shifted_obs = [[v + Fraction(7, 3) for v in row] for row in obs]
    assert exact_qgt_covariance(shifted_obs) == cov
    for a in range(3):
        for b in range(3):
            assert cov[a][b] == cov[b][a]
    for v in [(1, 0, 0), (1, -1, 0), (2, -1, 3), (1, 1, -2)]:
        qf = sum(
            Fraction(v[a] * v[b]) * cov[a][b] for a in range(3) for b in range(3)
        )
        assert qf >= 0


def test_negative_invalid_inputs_rejected() -> None:
    """Build Standard B06: negative tests verifying invalid arguments raise ValueError."""
    with pytest.raises(ValueError):
        exact_clifford_level([Fraction(0)] * 4, p=4, ell=1)  # composite p
    with pytest.raises(ValueError):
        exact_clifford_level([Fraction(0)] * 3, p=2, ell=2)  # wrong length
    with pytest.raises(ValueError):
        projective_dirs(p=4, ell=2)  # composite p
    with pytest.raises(ValueError):
        verify_carry_spt(p=3, length=1)  # L < 2
    with pytest.raises(ValueError):
        vec_dot([1, 0], [1], p=2)  # mismatched lengths
    with pytest.raises(ValueError):
        decode_vec(-1, p=2, ell=2)  # negative index


@settings(max_examples=1000, derandomize=True, deadline=None)
@given(st.lists(st.integers(min_value=0, max_value=3), min_size=4, max_size=4))
def test_hypothesis_binary_radon_and_p_scaling(vals: list[int]) -> None:
    """Build Standard B10: 1,000 derandomized property cases for p=2, ell=2."""
    phi = [Fraction(v, 4) for v in vals]
    lvl = exact_clifford_level(phi, 2, 2)
    if lvl >= 1:
        p_phi = [mod1(2 * q) for q in phi]
        assert exact_clifford_level(p_phi, 2, 2) <= lvl - 1
    rep = verify_radon_eq119(phi, 2, 2)
    assert rep["pass"] is True
    # Metamorphic relation (B14): global phase shift leaves exact Clifford level invariant!
    shifted = [mod1(q + Fraction(3, 8)) for q in phi]
    assert exact_clifford_level(shifted, 2, 2) == lvl
    # Metamorphic relation (B14): domain translation leaves exact Clifford level invariant!
    translated = [phi[encode_vec(vec_add(decode_vec(i, 2, 2), (1, 1), 2), 2)] for i in range(4)]
    assert exact_clifford_level(translated, 2, 2) == lvl


@settings(max_examples=1000, derandomize=True, deadline=None)
@given(st.lists(st.integers(min_value=0, max_value=8), min_size=9, max_size=9))
def test_hypothesis_ternary_cgk_lift(vals: list[int]) -> None:
    """Build Standard B10: 1,000 derandomized property cases for p=3, ell=2 CGK lift."""
    phi = [Fraction(v, 9) for v in vals]
    lvl = exact_clifford_level(phi, 3, 2)
    tilde = cgk_lift(phi, 3, 2)
    assert exact_clifford_level(tilde, 3, 2) <= lvl + 2
    for x_idx in range(9):
        assert mod1(3 * tilde[x_idx]) == mod1(phi[x_idx] - phi[0])
    # Metamorphic relation (B14): negating phase preserves exact Clifford level!
    neg_phi = [mod1(-q) for q in phi]
    assert exact_clifford_level(neg_phi, 3, 2) == lvl
    # Radon reconstruction matches exact target
    dirs, gates = radon_decompose_eq119(phi, 3, 2)
    for x_idx in range(9):
        x = decode_vec(x_idx, 3, 2)
        recon = mod1(sum((fw[vec_dot(w, x, 3)] for w, fw in zip(dirs, gates)), Fraction(0)))
        assert recon == mod1(phi[x_idx])
