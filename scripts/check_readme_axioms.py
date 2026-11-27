#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Strict Lean 4 axiom auditor, README/CLAIMS consistency checker, and live negative tamper rejection test."""

from __future__ import annotations

import argparse
import re
import subprocess
import tempfile
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
LEAN_DIR = ROOT / "lean"
PERMITTED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED_DECL_COUNT = 33


def check_axiom_output(text: str) -> None:
    pattern = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", re.M)
    matches = pattern.findall(text)
    if len(matches) != EXPECTED_DECL_COUNT:
        raise AssertionError(
            f"Expected {EXPECTED_DECL_COUNT} audited declarations, found {len(matches)}"
        )
    for decl, ax_str in matches:
        axioms = {a.strip() for a in ax_str.split(",") if a.strip()}
        forbidden = axioms - PERMITTED_AXIOMS
        if forbidden:
            raise AssertionError(f"Declaration '{decl}' uses forbidden axioms: {sorted(forbidden)}")
    print(f"AXIOM AUDIT PASS: {len(matches)}/{EXPECTED_DECL_COUNT} declarations strictly within {sorted(PERMITTED_AXIOMS)}")


def run_live_negative_tamper_test() -> None:
    """Injects a custom `axiom forged_tamper : False` in a temporary Lean file importing PalomarSolution
    and verifies that our axiom checker strictly REJECTS the tampered proof."""
    tamper_src = (
        "module\n"
        "import Challenge\n"
        "axiom forged_tamper : False\n"
        "theorem tampered_t4 : Challenge.T4Stmt := False.elim forged_tamper\n"
        "#print axioms tampered_t4\n"
    )
    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=str(LEAN_DIR), delete=False, encoding="utf-8") as tf:
        tf.write(tamper_src)
        tmp_path = Path(tf.name)
    try:
        proc = subprocess.run(
            ["lake", "env", "lean", str(tmp_path)],
            cwd=str(LEAN_DIR),
            capture_output=True,
            text=True,
            check=True,
        )
        out = proc.stdout + "\n" + proc.stderr
        m = re.search(r"'[^']*tampered_t4' depends on axioms: \[([^\]]*)\]", out)
        if not m:
            raise AssertionError(f"Tamper test did not emit #print axioms output: {out}")
        axioms = {a.strip() for a in m.group(1).split(",") if a.strip()}
        forbidden = axioms - PERMITTED_AXIOMS
        if "forged_tamper" not in forbidden:
            raise AssertionError(f"Tamper detector failed to catch forged_tamper: {axioms}")
        print(f"LIVE NEGATIVE TAMPER TEST PASS: forged axiom strictly rejected ({sorted(forbidden)})")
    finally:
        tmp_path.unlink(missing_ok=True)


def check_readme_and_claims() -> None:
    readme = (ROOT / "README.md").read_text(encoding="utf-8")
    claims = (ROOT / "CLAIMS.md").read_text(encoding="utf-8")
    for token in ("propext", "Classical.choice", "Quot.sound", "33 / 33", "[OPEN]"):
        if token not in readme:
            raise AssertionError(f"README.md missing required transparency/axiom token: {token}")
    for token in ("propext", "Classical.choice", "Quot.sound", "What Would Prove Us Wrong", "[OPEN]"):
        if token not in claims:
            raise AssertionError(f"CLAIMS.md missing required token: {token}")
    print("README.md & CLAIMS.md axiom/boundary consistency: PASS")


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify-file", type=Path, default=None, help="Path to saved VerifyAxioms.lean output")
    parser.add_argument("--run-tamper-test", action="store_true", help="Run live negative axiom tamper rejection test")
    args = parser.parse_args()

    if args.verify_file is not None:
        text = args.verify_file.read_text(encoding="utf-8")
    else:
        proc = subprocess.run(
            ["lake", "env", "lean", "VerifyAxioms.lean"],
            cwd=str(LEAN_DIR),
            capture_output=True,
            text=True,
            check=True,
        )
        text = proc.stdout + "\n" + proc.stderr

    check_axiom_output(text)
    check_readme_and_claims()
    if args.run_tamper_test:
        run_live_negative_tamper_test()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
