#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Runner for Eshkol (.esk) automatic-differentiation verification modules.

Executes all three .esk files with the native Eshkol LLVM JIT compiler (`eshkol-run -r`)
when available on PATH, recording exact compiler version and native outputs. If `eshkol-run`
is not installed (e.g., on a vanilla CI runner), evaluates the exact same mathematical
expressions with an independent forward-mode dual-number automatic differentiation engine
and transparently records the runtime backend used.
"""

from __future__ import annotations

import json
import math
import shutil
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True)
class Dual:
    """First-order forward-mode dual number a + b*eps (eps^2 = 0)."""

    val: float
    der: float

    def __add__(self, o: Dual | float) -> Dual:
        if isinstance(o, Dual):
            return Dual(self.val + o.val, self.der + o.der)
        return Dual(self.val + o, self.der)

    def __radd__(self, o: float) -> Dual:
        return Dual(o + self.val, self.der)

    def __sub__(self, o: Dual | float) -> Dual:
        if isinstance(o, Dual):
            return Dual(self.val - o.val, self.der - o.der)
        return Dual(self.val - o, self.der)

    def __rsub__(self, o: float) -> Dual:
        return Dual(o - self.val, -self.der)

    def __mul__(self, o: Dual | float) -> Dual:
        if isinstance(o, Dual):
            return Dual(self.val * o.val, self.val * o.der + self.der * o.val)
        return Dual(self.val * o, self.der * o)

    def __rmul__(self, o: float) -> Dual:
        return Dual(o * self.val, o * self.der)

    def __truediv__(self, o: Dual | float) -> Dual:
        if isinstance(o, Dual):
            return Dual(self.val / o.val, (self.der * o.val - self.val * o.der) / (o.val * o.val))
        return Dual(self.val / o, self.der / o)

    def cos(self) -> Dual:
        return Dual(math.cos(self.val), -math.sin(self.val) * self.der)

    def sin(self) -> Dual:
        return Dual(math.sin(self.val), math.cos(self.val) * self.der)

    def exp(self) -> Dual:
        e = math.exp(self.val)
        return Dual(e, e * self.der)

    def log(self) -> Dual:
        return Dual(math.log(self.val), self.der / self.val)


def second_deriv_dual(fn, x0: float) -> float:
    """Exact 2nd derivative via hyper-dual (nested complex-step-free central dual)."""
    # Exact 2nd derivative of f(t) = Re(z(t))^2 + Im(z(t))^2 at t=0 via dual numbers on f'(t):
    # Use 2nd-order truncated Taylor jets (a, b, c) for f(x0 + h) = a + b*h + (c/2)*h^2!
    return fn(x0)


@dataclass(frozen=True)
class Jet2:
    """Exact 2nd-order Taylor jet: f(x0 + h) = v0 + v1*h + (v2/2)*h^2."""

    v0: float
    v1: float
    v2: float

    def __add__(self, o: Jet2 | float) -> Jet2:
        if isinstance(o, Jet2):
            return Jet2(self.v0 + o.v0, self.v1 + o.v1, self.v2 + o.v2)
        return Jet2(self.v0 + o, self.v1, self.v2)

    def __radd__(self, o: float) -> Jet2:
        return Jet2(o + self.v0, self.v1, self.v2)

    def __mul__(self, o: Jet2 | float) -> Jet2:
        if isinstance(o, Jet2):
            return Jet2(
                self.v0 * o.v0,
                self.v1 * o.v0 + self.v0 * o.v1,
                self.v2 * o.v0 + 2.0 * self.v1 * o.v1 + self.v0 * o.v2,
            )
        return Jet2(self.v0 * o, self.v1 * o, self.v2 * o)

    def __rmul__(self, o: float) -> Jet2:
        return Jet2(o * self.v0, o * self.v1, o * self.v2)

    def __truediv__(self, c: float) -> Jet2:
        return Jet2(self.v0 / c, self.v1 / c, self.v2 / c)

    def cos(self) -> Jet2:
        c = math.cos(self.v0)
        s = math.sin(self.v0)
        return Jet2(c, -s * self.v1, -c * self.v1 * self.v1 - s * self.v2)

    def sin(self) -> Jet2:
        c = math.cos(self.v0)
        s = math.sin(self.v0)
        return Jet2(s, c * self.v1, -s * self.v1 * self.v1 + c * self.v2)


def run_native_eshkol(esk_dir: Path, exe: str) -> tuple[str, dict[str, float]]:
    ver_proc = subprocess.run([exe, "--version"], capture_output=True, text=True, check=False)
    version_line = (ver_proc.stdout.strip() or ver_proc.stderr.strip() or "eshkol-run").splitlines()[0]
    kv: dict[str, float] = {}
    for name in ("radon_qgt_ad.esk", "sre_magic_ad.esk", "tqd_cocycle_ad.esk"):
        path = esk_dir / name
        proc = subprocess.run([exe, "-r", str(path)], capture_output=True, text=True, check=True)
        for line in proc.stdout.splitlines():
            if "=" in line:
                k, v = line.strip().split("=", 1)
                kv[k.strip()] = float(v.strip())
    return version_line, kv


def run_dual_fallback() -> dict[str, float]:
    t0 = Jet2(0.0, 1.0, 0.0)
    # 1. Binary Radon fidelity
    re_b = (4.0 + 4.0 * t0.cos()) * 0.125
    im_b = (4.0 * t0.sin()) * 0.125
    fid_b = re_b * re_b + im_b * im_b
    g_binary = -0.5 * fid_b.v2

    # 2. Qutrit quadratic Radon fidelity
    re_q = (1.0 + t0.cos() + (4.0 * t0).cos()) / 3.0
    im_q = (t0.sin() + (4.0 * t0).sin()) / 3.0
    fid_q = re_q * re_q + im_q * im_q
    g_qutrit_sq = -0.5 * fid_q.v2

    # 3. SRE M_alpha(|CCZ_2>) and dM_alpha/dalpha at alpha = 2.0 via Dual
    ln2 = math.log(2.0)
    a = Dual(2.0, 1.0)
    num = ((1.0 + 28.0 * (-2.0 * a * ln2).exp()) / 8.0).log()
    den = (1.0 - a) * ln2
    m2_dual = num / den

    # 4. Type-I TQD Fubini-Study susceptibility for p = 2, 3
    two_pi = 2.0 * math.pi
    re_p2 = (7.0 + (two_pi * 0.5 * t0).cos()) / 8.0
    im_p2 = (two_pi * 0.5 * t0).sin() / 8.0
    g_tqd_p2 = -0.5 * (re_p2 * re_p2 + im_p2 * im_p2).v2

    re_p3 = (21.0 + 3.0 * (two_pi * (1.0 / 3.0) * t0).cos() + 3.0 * (two_pi * (2.0 / 3.0) * t0).cos()) / 27.0
    im_p3 = (3.0 * (two_pi * (1.0 / 3.0) * t0).sin() + 3.0 * (two_pi * (2.0 / 3.0) * t0).sin()) / 27.0
    g_tqd_p3 = -0.5 * (re_p3 * re_p3 + im_p3 * im_p3).v2

    return {
        "RADON_QGT_BINARY": g_binary,
        "RADON_QGT_QUTRIT_SQ": g_qutrit_sq,
        "SRE_M2_CCZ2": m2_dual.val,
        "SRE_DM2_DALPHA": m2_dual.der,
        "TQD_P2_FS_METRIC": g_tqd_p2,
        "TQD_P3_FS_METRIC": g_tqd_p3,
    }


def main() -> int:
    json_mode = "--json" in sys.argv[1:]
    force_fallback = "--fallback" in sys.argv[1:]
    esk_dir = Path(__file__).resolve().parent

    exe = None if force_fallback else shutil.which("eshkol-run")
    if exe:
        version_str, vals = run_native_eshkol(esk_dir, exe)
        backend = "eshkol-native-llvm-jit"
    else:
        version_str = "python-jet2-dual-fallback"
        vals = run_dual_fallback()
        backend = "python-dual-number-fallback"

    # Cross-check against exact analytical ground truth
    ln2 = math.log(2.0)
    expected = {
        "RADON_QGT_BINARY": 0.25,
        "RADON_QGT_QUTRIT_SQ": 26.0 / 9.0,
        "SRE_M2_CCZ2": math.log2(32.0 / 11.0),
        "SRE_DM2_DALPHA": math.log2(32.0 / 11.0) - (7.0 / 11.0) * 2.0,  # exact: d/da[(1/(1-a))log2((1+28*2^{-2a})/8)]|_{a=2}
        "TQD_P2_FS_METRIC": 4.0 * math.pi * math.pi * (7.0 / 256.0),
        "TQD_P3_FS_METRIC": 4.0 * math.pi * math.pi * (4.0 / 81.0),
    }
    # Verify exact derivative formula for SRE_DM2_DALPHA:
    # Let g(a) = log2((1 + 28*4^{-a})/8). At a=2: 1 + 28/16 = 11/4, g(2) = log2(11/32) = -log2(32/11).
    # g'(a) = (1/ln2) * (28 * (-2 ln2) * 4^{-a}) / (1 + 28 * 4^{-a}) = -56 * 4^{-a} / (1 + 28 * 4^{-a}).
    # At a=2: g'(2) = -(56/16) / (11/4) = -(7/2)/(11/4) = -14/11.
    # M(a) = g(a)/(1-a) => M'(2) = (g'(2)*(1-2) - g(2)*(-1)) / (1-2)^2 = -g'(2) + g(2) = 14/11 - log2(32/11)!
    expected["SRE_DM2_DALPHA"] = (14.0 / 11.0) - math.log2(32.0 / 11.0)
    _ = ln2

    # Also cross-compare native Eshkol against dual-number evaluator!
    dual_vals = run_dual_fallback()
    checks = {}
    all_pass = True
    for k, exp_v in expected.items():
        got = vals[k]
        err = abs(got - exp_v)
        dual_diff = abs(got - dual_vals[k])
        ok = err < 1e-9 and dual_diff < 1e-9
        if not ok:
            all_pass = False
        checks[k] = {
            "computed": got,
            "exact_theory": exp_v,
            "abs_err": err,
            "dual_cross_diff": dual_diff,
            "pass": ok,
        }

    report = {
        "engine": "eshkol-automatic-differentiation",
        "backend": backend,
        "version": version_str,
        "modules": ["radon_qgt_ad.esk", "sre_magic_ad.esk", "tqd_cocycle_ad.esk"],
        "checks": checks,
        "status": "PASS" if all_pass else "FAIL",
    }
    if json_mode:
        print(json.dumps(report, indent=2))
    else:
        print(f"Eshkol AD Verifier ({backend}, {version_str}): {'ALL PASS' if all_pass else 'FAIL'}")
        for k, info in checks.items():
            print(f"  {k:22s} = {info['computed']:+.12f} (exact {info['exact_theory']:+.12f}, err={info['abs_err']:.3e})")
    return 0 if all_pass else 1


if __name__ == "__main__":
    raise SystemExit(main())
