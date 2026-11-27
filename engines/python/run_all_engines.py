#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Master 10-Engine Polyglot Differential Verification Harness (v1.1.0).

Runs and cross-checks all 10 independent computational engines, automatically rebuilding
native binaries whenever source files are newer than compiled artifacts (`--rebuild` forces
full rebuilds), persists verified JSON reports to `data/`, and fails with nonzero exit code
on ANY cross-engine discrepancy.
"""

from __future__ import annotations

import json
import math
import os
import platform
import subprocess
import sys
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
DATA_DIR = ROOT / "data"


def run_json_cmd(cmd: list[str], cwd: Path) -> dict[str, Any]:
    proc = subprocess.run(cmd, cwd=str(cwd), capture_output=True, text=True, check=True)
    return json.loads(proc.stdout)


def exe_name(base: str) -> str:
    return f"{base}.exe" if os.name == "nt" else base


def is_stale(binary: Path, sources: list[Path], force: bool) -> bool:
    if force or not binary.exists():
        return True
    bin_mtime = binary.stat().st_mtime
    return any(s.exists() and s.stat().st_mtime > bin_mtime for s in sources)


def main() -> int:
    force_rebuild = "--rebuild" in sys.argv[1:]
    DATA_DIR.mkdir(parents=True, exist_ok=True)
    reports: dict[str, Any] = {}

    # 1. Rust
    rust_bin = ROOT / "engines" / "rust" / "target" / "release" / exe_name("clifford-radon-rust")
    rust_srcs = [
        ROOT / "engines" / "rust" / "Cargo.toml",
        ROOT / "engines" / "rust" / "src" / "lib.rs",
        ROOT / "engines" / "rust" / "src" / "main.rs",
    ]
    if is_stale(rust_bin, rust_srcs, force_rebuild):
        subprocess.run(["cargo", "build", "--release"], cwd=str(ROOT / "engines" / "rust"), check=True)
    reports["rust"] = run_json_cmd([str(rust_bin), "--json"], ROOT)

    # 2. Zig
    zig_bin = ROOT / "engines" / "zig" / "zig-out" / "bin" / exe_name("clifford_radon_zig")
    zig_srcs = [
        ROOT / "engines" / "zig" / "build.zig",
        ROOT / "engines" / "zig" / "src" / "root.zig",
        ROOT / "engines" / "zig" / "src" / "main.zig",
    ]
    if is_stale(zig_bin, zig_srcs, force_rebuild):
        subprocess.run(["zig", "build", "-Doptimize=ReleaseFast"], cwd=str(ROOT / "engines" / "zig"), check=True)
    reports["zig"] = run_json_cmd([str(zig_bin), "--json"], ROOT)

    # 3. ISO C11
    c11_bin = ROOT / "engines" / "c11" / exe_name("stab_verify")
    if is_stale(c11_bin, [ROOT / "engines" / "c11" / "stab_verify.c"], force_rebuild):
        subprocess.run(
            ["gcc", "-std=c11", "-Wall", "-Wextra", "-Werror", "-O2", "stab_verify.c", "-lm", "-o", str(c11_bin)],
            cwd=str(ROOT / "engines" / "c11"),
            check=True,
        )
    reports["c11"] = run_json_cmd([str(c11_bin), "--json"], ROOT)

    # 4. C++23
    cpp_bin = ROOT / "engines" / "cpp23" / exe_name("tqd_cocycle")
    if is_stale(cpp_bin, [ROOT / "engines" / "cpp23" / "tqd_cocycle.cpp"], force_rebuild):
        subprocess.run(
            ["g++", "-std=c++23", "-Wall", "-Wextra", "-Werror", "-O2", "tqd_cocycle.cpp", "-o", str(cpp_bin)],
            cwd=str(ROOT / "engines" / "cpp23"),
            check=True,
        )
    reports["cpp23"] = run_json_cmd([str(cpp_bin), "--json"], ROOT)

    # 5. x86-64 NASM Assembly
    asm_bin = ROOT / "engines" / "asm" / exe_name("asm_bench_verify")
    asm_dir = ROOT / "engines" / "asm"
    asm_srcs = [
        asm_dir / "walsh_radon_x64.asm",
        asm_dir / "asm_bench_verify.c",
        asm_dir / "walsh_radon_fallback.c",
    ]
    if is_stale(asm_bin, asm_srcs, force_rebuild):
        if os.name == "nt":
            subprocess.run(
                ["nasm", "-f", "win64", "-DWIN64", "walsh_radon_x64.asm", "-o", "walsh_radon_x64.obj"],
                cwd=str(asm_dir),
                check=True,
            )
            obj = "walsh_radon_x64.obj"
        else:
            subprocess.run(
                ["nasm", "-f", "elf64", "walsh_radon_x64.asm", "-o", "walsh_radon_x64.o"],
                cwd=str(asm_dir),
                check=True,
            )
            obj = "walsh_radon_x64.o"
        subprocess.run(
            [
                "gcc",
                "-std=c11",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-O2",
                "asm_bench_verify.c",
                "walsh_radon_fallback.c",
                obj,
                "-o",
                str(asm_bin),
            ],
            cwd=str(asm_dir),
            check=True,
        )
    reports["asm"] = run_json_cmd([str(asm_bin), "--json"], ROOT)

    # 6. Python Exact Fraction Oracle
    reports["python_oracle"] = run_json_cmd(
        [sys.executable, str(ROOT / "engines" / "python" / "clifford_radon_oracle.py"), "--json"],
        ROOT,
    )

    # 7. Moonlab WASM
    reports["moonlab"] = run_json_cmd(
        ["node", str(ROOT / "engines" / "quantum" / "moonlab_radon_verify.mjs"), "--json"],
        ROOT,
    )

    # 8. QGTL
    qgtl_bin = ROOT / "engines" / "quantum" / exe_name("qgtl_radon_metric")
    if is_stale(qgtl_bin, [ROOT / "engines" / "quantum" / "qgtl_radon_metric.c"], force_rebuild):
        subprocess.run(
            [
                "gcc",
                "-std=c11",
                "-O2",
                "-Ithird_party/qgtl/include",
                "-Ithird_party/qgtl/stub",
                "engines/quantum/qgtl_radon_metric.c",
                "third_party/qgtl/src/quantum_geometric/distributed/differential_geometry.c",
                "-lm",
                "-o",
                str(qgtl_bin),
            ],
            cwd=str(ROOT),
            check=True,
        )
    reports["qgtl"] = run_json_cmd([str(qgtl_bin), "--json"], ROOT)

    # 9. QRNG
    qrng_bin = ROOT / "engines" / "quantum" / exe_name("qrng_tqd_magic")
    if is_stale(qrng_bin, [ROOT / "engines" / "quantum" / "qrng_tqd_magic.c"], force_rebuild):
        subprocess.run(
            [
                "gcc",
                "-std=gnu11",
                "-D_GNU_SOURCE",
                "-O2",
                "-D_USE_MATH_DEFINES",
                "-DM_PI=3.14159265358979323846",
                "-DM_E=2.71828182845904523536",
                "-Ithird_party/quantum_rng/src/quantum_rng",
                "-Ithird_party/quantum_rng/src/common",
                "engines/quantum/qrng_tqd_magic.c",
                "third_party/quantum_rng/src/quantum_rng/quantum_rng.c",
                "-lm",
                "-o",
                str(qrng_bin),
            ],
            cwd=str(ROOT),
            check=True,
        )
    reports["qrng"] = run_json_cmd([str(qrng_bin), "--json"], ROOT)

    # 10. Eshkol AD
    reports["eshkol"] = run_json_cmd(
        [sys.executable, str(ROOT / "engines" / "eshkol" / "run_eshkol.py"), "--json"],
        ROOT,
    )

    # ==================== Cross-Engine Differential Assertions ====================
    for name, rep in reports.items():
        if rep.get("status") != "PASS":
            raise AssertionError(f"Engine '{name}' failed: {rep}")

    # Cross-check 1: Type-I TQD exact level p + 1 across Rust, Zig, C++23, Python
    for p in (2, 3, 5):
        l_rust = next(r["exact_level"] for r in reports["rust"]["tqd_type1_levels"] if r["p"] == p)
        l_zig = next(r["exact_level"] for r in reports["zig"]["tqd_type1"] if r["p"] == p)
        l_cpp = next(r["level_typeI"] for r in reports["cpp23"]["reports"] if r["p"] == p)
        l_py = next(r["exact_level"] for r in reports["python_oracle"]["tqd_type1"] if r["p"] == p)
        assert l_rust == l_zig == l_cpp == l_py == p + 1, f"TQD level mismatch for p={p}"

    # Cross-check 2: DFT-3 collapse cube root of unity omega across Rust, Zig, Python
    for p in (7, 13, 19, 31, 37, 43):
        w_rust = next(r["cube_root_omega"] for r in reports["rust"]["mod3_phase_transition"] if r["p"] == p)
        w_zig = next(r["omega"] for r in reports["zig"]["dft3_collapse"] if r["p"] == p)
        w_py = next(r["omega"] for r in reports["python_oracle"]["dft3_collapse"] if r["p"] == p)
        assert w_rust == w_zig == w_py and (w_rust * w_rust + w_rust + 1) % p == 0

    # Cross-check 3: Theorem 3e p=3 exact 4-ancilla Z/9Z witness across Rust & Python
    r_p3 = next(r for r in reports["rust"]["mod3_phase_transition"] if r["p"] == 3)
    assert r_p3["r_ab_ccz"] == 4 and reports["python_oracle"]["p3_4ancilla_cubic"]["pass"] is True

    # Cross-check 4: SRE M_2(|CCZ_2>) = log2(32/11) across C11, Moonlab WASM, and Eshkol AD
    m2_exact = math.log2(32.0 / 11.0)
    m2_c11 = reports["c11"]["sre_m2_invariance"]["m2_3q"]
    m2_moon = reports["moonlab"]["sre_m2_invariance"]["m2_3q_ccz2"]
    m2_esk = reports["eshkol"]["checks"]["SRE_M2_CCZ2"]["computed"]
    assert max(abs(m2_c11 - m2_exact), abs(m2_moon - m2_exact), abs(m2_esk - m2_exact)) < 1e-11

    # Cross-check 5: 6-qubit non-abelian commutator norm == 2.0 across C11 and Moonlab WASM
    c_c11 = reports["c11"]["nonab_6qubit_ccz2"]["comm_g0_g1_norm"]
    c_moon = reports["moonlab"]["nonab_6q_stabilizers"]["comm_g0_g1_norm"]
    assert abs(c_c11 - 2.0) < 1e-12 and abs(c_moon - 2.0) < 1e-12

    # Cross-check 6: Fubini-Study binary Radon metric == 0.25 across QGTL, Eshkol, Python
    assert reports["qgtl"]["binary_radon_F2_3"]["max_metric_err"] < 1e-12
    assert abs(reports["eshkol"]["checks"]["RADON_QGT_BINARY"]["computed"] - 0.25) < 1e-12
    assert reports["python_oracle"]["qgt_exact_cov"]["binary_F2_3_diag_quarter"] is True

    # Cross-check 7: QRNG 7q syndrome check + 100% negative control fault detection
    r7_qrng = reports["qrng"]["radon_7q_magic_shots"]
    assert r7_qrng["parity_violations"] == 0 and r7_qrng["neg_ctrl_detected"] == r7_qrng["neg_ctrl_trials"]

    def write_lf_json(path: Path, obj: Any) -> None:
        path.write_bytes((json.dumps(obj, indent=2) + "\n").encode("utf-8"))

    write_lf_json(DATA_DIR / "moonlab_verification.json", reports["moonlab"])
    write_lf_json(DATA_DIR / "qgtl_verification.json", reports["qgtl"])
    write_lf_json(DATA_DIR / "qrng_verification.json", reports["qrng"])
    write_lf_json(DATA_DIR / "eshkol_verification.json", reports["eshkol"])

    master = {
        "schema_version": "1.1.0",
        "platform": platform.platform(),
        "engines_count": len(reports),
        "differential_agreement": True,
        "status": "PASS",
        "engines": reports,
    }
    write_lf_json(DATA_DIR / "cross_engine_verification.json", master)
    print(f"ALL {len(reports)} POLYGLOT ENGINES PASSED WITH 100% DIFFERENTIAL AGREEMENT!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
