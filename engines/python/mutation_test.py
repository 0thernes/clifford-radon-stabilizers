#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Targeted mathematical mutation testing for `clifford_radon_oracle.py`.

Verifies that our pytest test suite kills 100% of injected mathematical faults
(non-trivial mutations to Clifford-level detection, CGK lift, Radon Eq. (119),
DFT-3 collapse, Type-I TQD carry, 1D carry SPT, and QGT covariance).
"""

from __future__ import annotations

import json
import subprocess
import sys
import tempfile
from pathlib import Path

MUTANTS: list[tuple[str, str, str]] = [
    ("M1_cgk_wrong_exponent", "p_pow = p ** (ell - 1)", "p_pow = p ** ell"),
    ("M2_radon_wrong_c_ortho", "c_ortho = 0 if ell == 1 else (p ** (ell - 1) - 1) // (p - 1)", "c_ortho = 0"),
    ("M3_dft3_wrong_inv18", "inv18 = pow(18, p - 2, p)", "inv18 = pow(12, p - 2, p)"),
    ("M4_tqd_drop_carry", "carry = (b + c) // p", "carry = (b + c) % p"),
    ("M5_carry_spt_shift_ineq", "return Fraction(1, p) if x > y else Fraction(0)", "return Fraction(1, p) if x > y + 1 else Fraction(0)"),
    ("M6_qgt_drop_mean_sub", "acc += (observables[a][i] - means[a]) * (observables[b][i] - means[b])",
     "acc += observables[a][i] * observables[b][i]"),
    ("M7_clifford_level_off_by_one", "return lvl", "return lvl + 1"),
    ("M8_mod1_identity_broken", "return Fraction(q.numerator % q.denominator, q.denominator)", "return q"),
    ("M9_p3_4ancilla_wrong_sign", "+ f_neg[(x + y + z) % 3]", "+ f_pos[(x + y + z) % 3]"),
]


def main() -> int:
    eng_dir = Path(__file__).resolve().parent
    src_path = eng_dir / "clifford_radon_oracle.py"
    test_path = eng_dir / "test_oracle.py"
    original = src_path.read_text(encoding="utf-8")
    test_src = test_path.read_text(encoding="utf-8")

    killed = 0
    results = []
    for name, target, replacement in MUTANTS:
        assert target in original, f"Mutation target not found for {name}: {target}"
        mutated = original.replace(target, replacement, 1)
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            (td_path / "clifford_radon_oracle.py").write_text(mutated, encoding="utf-8")
            (td_path / "test_oracle.py").write_text(test_src, encoding="utf-8")
            proc = subprocess.run(
                [sys.executable, "-m", "pytest", "-q", "test_oracle.py"],
                cwd=str(td_path),
                capture_output=True,
                text=True,
                check=False,
            )
            is_killed = proc.returncode != 0
            if is_killed:
                killed += 1
            results.append({"mutant": name, "killed": is_killed, "exit_code": proc.returncode})

    kill_rate = killed / len(MUTANTS)
    report = {
        "total_mutants": len(MUTANTS),
        "killed": killed,
        "kill_rate": kill_rate,
        "results": results,
        "status": "PASS" if killed == len(MUTANTS) else "FAIL",
    }
    if "--json" in sys.argv[1:]:
        print(json.dumps(report, indent=2))
    else:
        print(f"Mutation Testing: {killed}/{len(MUTANTS)} killed ({kill_rate * 100:.1f}%) — {report['status']}")
        for r in results:
            print(f"  {r['mutant']:32s} -> {'KILLED' if r['killed'] else 'SURVIVED'}")
    return 0 if killed == len(MUTANTS) else 1


if __name__ == "__main__":
    raise SystemExit(main())
