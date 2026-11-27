#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Minimal quickstart example demonstrating Conjecture B.5 Eq. (119) Radon decomposition
and the Modulo-3 CCZ_p phase transition using the exact Fraction oracle.
"""

from __future__ import annotations

import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "engines" / "python"))

from clifford_radon_oracle import (  # noqa: E402
    decode_vec,
    mod1,
    verify_dft3_collapse,
    verify_radon_eq119,
    verify_tqd_type1,
)


def main() -> None:
    # 1. Constructive Eq. (119) Radon decomposition of 3-qubit CCZ_2
    phi_ccz2 = [
        mod1(Fraction(x0 * x1 * x2, 2))
        for x0, x1, x2 in (decode_vec(i, 2, 3) for i in range(8))
    ]
    r_ccz2 = verify_radon_eq119(phi_ccz2, p=2, ell=3)
    print(f"3-qubit CCZ_2 Radon Eq. (119): level={r_ccz2['exact_level']}, "
          f"dirs={r_ccz2['num_dirs']}, max_site_lvl={r_ccz2['max_gate_level']}, pass={r_ccz2['pass']}")

    # 2. Modulo-3 DFT-3 collapse at p = 7 (p == 1 mod 3 => r_ab = 3)
    r_dft = verify_dft3_collapse(7)
    print(f"p=7 DFT-3 collapse: omega={r_dft['omega']}, std_lvl={r_dft['std_level']}, "
          f"anc_lvl={r_dft['anc_level']}, pass={r_dft['pass']}")

    # 3. Canonical Type-I TQD exact Clifford level p + 1 for p = 2, 3, 5
    for p in (2, 3, 5):
        r_tqd = verify_tqd_type1(p)
        print(f"Type-I TQD p={p}: exact_level={r_tqd['exact_level']} (expected {p+1}), pass={r_tqd['pass']}")


if __name__ == "__main__":
    main()
