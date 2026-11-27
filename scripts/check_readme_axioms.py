#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Verify Lean 4.35.0 `#print axioms` output against strictly standard axioms
`{propext, Classical.choice, Quot.sound}`, enforce verbatim parity with the
`README.md` `#print axioms` disclosure block (Playbook v1.3 #4), and run a
live negative tamper test injecting a forged axiom to confirm rejection.
"""

from __future__ import annotations

import argparse
import re
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEAN_DIR = ROOT / "lean"
README_PATH = ROOT / "README.md"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

EXPECTED_DECLS = [
    "CliffordRadon.Palomar.prove_t1a",
    "CliffordRadon.Palomar.prove_t1b",
    "CliffordRadon.Palomar.prove_t1c",
    "CliffordRadon.Palomar.prove_t1d",
    "CliffordRadon.Palomar.prove_t2a",
    "CliffordRadon.Palomar.prove_t2b",
    "CliffordRadon.Palomar.prove_t2c",
    "CliffordRadon.Palomar.prove_t3a",
    "CliffordRadon.Palomar.prove_t3b",
    "CliffordRadon.Palomar.prove_t3c",
    "CliffordRadon.Palomar.prove_t3d",
    "CliffordRadon.Palomar.prove_t3e",
    "CliffordRadon.Palomar.prove_t3f",
    "CliffordRadon.Palomar.prove_t3g",
    "CliffordRadon.Palomar.prove_t4",
    "CliffordRadon.Palomar.prove_t5a",
    "CliffordRadon.Palomar.prove_t5b",
    "CliffordRadon.Palomar.prove_t5c",
    "CliffordRadon.Palomar.prove_t5d",
    "CliffordRadon.Palomar.prove_t6a",
    "CliffordRadon.Palomar.prove_t6b",
    "CliffordRadon.Palomar.prove_t6c",
    "CliffordRadon.Palomar.prove_all_clifford_radon_theorems",
    "CliffordRadon.faithfulMomentRing_chi_nontriv",
    "CliffordRadon.nonvacuity_pillar1_orbit_and_cgk",
    "CliffordRadon.nonvacuity_pillar2_conjecture_B5",
    "CliffordRadon.nonvacuity_pillar3_ancilla_transition",
    "CliffordRadon.nonvacuity_pillar4_5_tqd_and_spt",
    "CliffordRadon.nonvacuity_pillar6_qgt_and_sre",
    "CliffordRadon.refute_tqd_p2_in_level2",
    "CliffordRadon.refute_tqd_p3_in_level3",
    "CliffordRadon.refute_ccz2_3ancilla",
    "CliffordRadon.refute_ccz3_3ancilla",
    "CliffordRadon.refute_ccz5_3ancilla",
    "CliffordRadon.refute_qubit_ccz_trivial_direction",
    "CliffordRadon.refute_carry_p2_open_constant",
    "CliffordRadon.refute_nonabelian_ccz_commutes_p2",
]

AXIOM_LINE_RE = re.compile(r"^'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]\s*$")
NO_AXIOM_RE = re.compile(r"^'([^']+)'\s+does not depend on any axioms\s*$")


def parse_axiom_output(text: str) -> dict[str, set[str]]:
    found: dict[str, set[str]] = {}
    for raw in text.splitlines():
        line = raw.strip()
        m1 = AXIOM_LINE_RE.match(line)
        if m1:
            axs = {a.strip() for a in m1.group(2).split(",") if a.strip()}
            found[m1.group(1)] = axs
            continue
        m2 = NO_AXIOM_RE.match(line)
        if m2:
            found[m2.group(1)] = set()
    return found


def verify_axiom_text(text: str, check_readme: bool = True) -> None:
    parsed = parse_axiom_output(text)
    missing = [d for d in EXPECTED_DECLS if d not in parsed]
    if missing:
        raise AssertionError(f"Missing expected #print axioms declarations: {missing}")

    for decl, axs in parsed.items():
        forbidden = axs - ALLOWED_AXIOMS
        if forbidden:
            raise AssertionError(f"Forbidden axioms in {decl}: {sorted(forbidden)}")

    if check_readme and README_PATH.exists():
        readme = README_PATH.read_text(encoding="utf-8")
        # Require verbatim axiom lines for every audited declaration inside README.md!
        live_lines = [ln.strip() for ln in text.splitlines() if AXIOM_LINE_RE.match(ln.strip()) or NO_AXIOM_RE.match(ln.strip())]
        missing_in_readme = [ln for ln in live_lines if ln not in readme]
        if missing_in_readme:
            raise AssertionError(
                f"README.md verbatim #print axioms block out of sync ({len(missing_in_readme)} lines missing, first: {missing_in_readme[0]})"
            )


def run_live_negative_tamper_test() -> None:
    with tempfile.TemporaryDirectory(prefix="axiom_tamper_") as tmp:
        tamper_file = Path(tmp) / "TamperProbe.lean"
        tamper_file.write_text(
            "axiom forged_tamper : False\n"
            "theorem tampered_probe : False := forged_tamper\n"
            "#print axioms tampered_probe\n",
            encoding="utf-8",
        )
        proc = subprocess.run(
            ["lake", "env", "lean", str(tamper_file)],
            cwd=str(LEAN_DIR),
            capture_output=True,
            text=True,
            check=True,
        )
        parsed = parse_axiom_output(proc.stdout)
        probe_matches = {k: v for k, v in parsed.items() if k.endswith("tampered_probe")}
        if not probe_matches:
            raise AssertionError(f"Tamper test could not parse output:\n{proc.stdout}")
        rejected = any(bool(axs - ALLOWED_AXIOMS) for axs in probe_matches.values())
        if not rejected:
            raise AssertionError("NEGATIVE TAMPER TEST FAILED: forged_tamper was NOT rejected!")


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify-file", type=Path, help="Pre-captured VerifyAxioms.lean stdout file")
    parser.add_argument("--skip-readme", action="store_true", help="Skip README verbatim check")
    parser.add_argument("--run-tamper-test", action="store_true", help="Run live forged-axiom negative test")
    args = parser.parse_args()

    if args.verify_file:
        out = args.verify_file.read_text(encoding="utf-8")
    else:
        proc = subprocess.run(
            ["lake", "env", "lean", "VerifyAxioms.lean"],
            cwd=str(LEAN_DIR),
            capture_output=True,
            text=True,
            check=True,
        )
        out = proc.stdout

    verify_axiom_text(out, check_readme=not args.skip_readme)
    print(f"Axiom Gate PASS: {len(EXPECTED_DECLS)}/{len(EXPECTED_DECLS)} declarations strictly within {sorted(ALLOWED_AXIOMS)}.")

    if args.run_tamper_test:
        run_live_negative_tamper_test()
        print("Live Negative Tamper Gate PASS: injected `forged_tamper` axiom strictly rejected.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
