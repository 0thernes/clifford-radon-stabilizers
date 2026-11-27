#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Pytest + Hypothesis property-based test suite for the exact Fraction oracle."""

from __future__ import annotations

from fractions import Fraction

import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

from clifford_radon_oracle import (
    exact_clifford_level,
    exact_qgt_covariance,
    mod1,
    radon_decompose_eq119,
    run_full_oracle,
    vec_dot,
    verify_carry_spt,
    verify_dft3_collapse,
    verify_radon_eq119,
    verify_tqd_type1,
    decode_vec,
)


def test_full_oracle_suite_passes() -> None:
    rep = run_full_oracle()
    assert rep["status"] == "PASS"


@pytest.mark.parametrize("p", [7, 13, 19, 31, 37])
def test_theorem3c_dft3_positive_branch(p: int) -> None:
    res = verify_dft3_collapse(p)
    assert res["pass"] is True
    assert res["std_level"] == 3
    assert res["anc_level"] == 3


@pytest.mark.parametrize("p", [2, 3, 5])
def test_theorem4a_tqd_canonical_level_p_plus_1(p: int) -> None:
    res = verify_tqd_type1(p)
    assert res["pass"] is True
    assert res["exact_level"] == p + 1


@pytest.mark.parametrize("p,L,expected_ring", [(2, 2, 1), (2, 3, 2), (3, 2, 2), (3, 3, 3), (5, 2, 4)])
def test_theorem5d_carry_spt_and_2gon_cancellation(p: int, L: int, expected_ring: int) -> None:
    res = verify_carry_spt(p, L)
    assert res["pass"] is True
    assert res["segment_level"] == p
    assert res["ring_level"] == expected_ring


@settings(max_examples=40, deadline=None)
@given(
    p=st.sampled_from([2, 3]),
    vals=st.lists(st.integers(min_value=0, max_value=11), min_size=9, max_size=9),
)
def test_hypothesis_random_radon_universality_and_level_drop(p: int, vals: list[int]) -> None:
    ell = 2
    n = p**ell
    den = p * p
    phi = [mod1(Fraction(v, den)) for v in vals[:n]]
    lvl = exact_clifford_level(phi, p, ell)
    # Theorem 1a: p-scaling level drop
    if lvl >= p - 1:
        p_phi = [mod1(q * p) for q in phi]
        assert exact_clifford_level(p_phi, p, ell) <= lvl - (p - 1)
    # Theorem 2b: Eq. (119) Radon reconstruction & level preservation
    dirs, gates = radon_decompose_eq119(phi, p, ell)
    assert len(dirs) == (p**ell - 1) // (p - 1)
    assert all(exact_clifford_level(fw, p, 1) <= lvl for fw in gates)
    for idx, target in enumerate(phi):
        x = decode_vec(idx, p, ell)
        acc = mod1(sum((fw[vec_dot(w, x, p)] for w, fw in zip(dirs, gates)), Fraction(0)))
        assert acc == target


def test_theorem6_qgt_psd_property() -> None:
    obs = [
        [Fraction(i % 3) for i in range(9)],
        [Fraction((i % 3) ** 2) for i in range(9)],
    ]
    cov = exact_qgt_covariance(obs)
    assert cov[0][0] == Fraction(2, 3)
    assert cov[0][1] == Fraction(4, 3)
    assert cov[1][1] == Fraction(26, 9)
    # Determinant >= 0 confirms PSD!
    det = cov[0][0] * cov[1][1] - cov[0][1] * cov[1][0]
    assert det > 0
