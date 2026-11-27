#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Generate publication-grade vector PDF figures directly from verified data/*.json,
plus a crisp 1280x640 raster PNG social preview (`docs/media/social-preview.png`) for GitHub.
"""

from __future__ import annotations

import json
import math
from pathlib import Path
from typing import Any

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
DATA_PATH = ROOT / "data" / "cross_engine_verification.json"
FIG_DIR = ROOT / "paper" / "figures"
MEDIA_DIR = ROOT / "docs" / "media"


def configure_style() -> None:
    plt.rcParams.update({
        "font.family": "serif",
        "font.serif": ["DejaVu Serif", "Computer Modern Roman", "Times New Roman"],
        "mathtext.fontset": "cm",
        "font.size": 9.5,
        "axes.titlesize": 10.5,
        "axes.labelsize": 9.5,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
        "legend.fontsize": 8.0,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "axes.grid": True,
        "grid.alpha": 0.25,
        "grid.linestyle": "--",
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
    })


def fig1_mod3_phase_transition(data: dict[str, Any]) -> None:
    """Figure 1: Exact Arithmetic Modulo-3 Phase Transition of CCZ_p Ancilla Complexity."""
    rows = data["engines"]["rust"]["mod3_phase_transition"]
    primes = [r["p"] for r in rows]
    r_ab = [r["r_ab_ccz"] for r in rows]
    mod3 = [r["p_mod_3"] for r in rows]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.0, 2.85), gridspec_kw={"width_ratios": [1.55, 1.0]})

    x = np.arange(len(primes))
    colors = ["#1b7837" if m == 1 else "#c51b7d" for m in mod3]
    ax1.axhline(
        3.0,
        color="#2166ac",
        linestyle="--",
        linewidth=1.2,
        zorder=1,
        label=r"Non-abelian $r_{\mathrm{nonab}}(\mathrm{CCZ}_p) = 3$ (Thm. 3b)",
    )
    ax1.scatter(x, r_ab, c=colors, s=55, zorder=3, edgecolors="#111111", linewidths=0.6)
    for xi, yi, m in zip(x, r_ab, mod3):
        ax1.plot([xi, xi], [3.0, yi], color="#c51b7d" if m != 1 else "#1b7837", alpha=0.45, linewidth=1.4, zorder=2)

    ax1.scatter(
        [],
        [],
        c="#1b7837",
        s=45,
        edgecolors="#111",
        linewidths=0.6,
        label=r"$p \equiv 1\ (\mathrm{mod}\ 3)$: $r_{\mathrm{ab}} = 3$ (Thm. 3c, 3f)",
    )
    ax1.scatter(
        [],
        [],
        c="#c51b7d",
        s=45,
        edgecolors="#111",
        linewidths=0.6,
        label=r"$p = 3$ or $p \equiv 2\ (\mathrm{mod}\ 3)$: $r_{\mathrm{ab}} = 4$ (Thm. 3d, 3e)",
    )

    ax1.set_xticks(x)
    ax1.set_xticklabels([str(p) for p in primes])
    ax1.set_yticks([2, 3, 4, 5])
    ax1.set_ylim(2.4, 4.75)
    ax1.set_xlabel(r"Prime qudit dimension $p$")
    ax1.set_ylabel(r"Exact minimum ancilla count $r$")
    ax1.set_title(r"(a) Exact Modulo-3 Ancilla Transition for $\mathrm{CCZ}_p$")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92, edgecolor="#cccccc")

    asm_rows = data["engines"]["asm"]["theorem_3a_cases"][:9]
    ells = [r["ell"] for r in asm_rows]
    rab_lb = [r["r_ab_lower_bound"] for r in asm_rows]
    proj_dirs = [r["odd_walsh_dirs"] for r in asm_rows]

    ax2.semilogy(
        ells,
        proj_dirs,
        "o-",
        color="#762a83",
        markersize=4.5,
        linewidth=1.4,
        label=r"$|\mathbb{P}^{\ell-1}(\mathbb{F}_2)| = 2^\ell - 1$",
    )
    ax2.semilogy(
        ells,
        rab_lb,
        "s--",
        color="#d95f02",
        markersize=4.5,
        linewidth=1.4,
        label=r"$r_{\mathrm{ab}}(C^{\ell-1}Z) = 2^\ell - 1 - \ell$",
    )
    ax2.set_xlabel(r"Control arity $\ell$ (qubits)")
    ax2.set_ylabel(r"Required projective directions / ancillas")
    ax2.set_title(r"(b) Binary Walsh Parity Lower Bound (Thm. 3a)")
    ax2.set_xticks(ells)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92, edgecolor="#cccccc")

    fig.tight_layout(pad=0.8)
    fig.savefig(FIG_DIR / "fig1_mod3_transition.pdf", bbox_inches="tight")
    plt.close(fig)


def fig2_tqd_clifford_scaling(data: dict[str, Any]) -> None:
    """Figure 2: Canonical TQD Type-I/II Level p+1 vs Type-III Level 3 & 1D Carry SPT Saturation."""
    cpp_rows = data["engines"]["cpp23"]["reports"]
    primes = [r["p"] for r in cpp_rows]
    lvl_i = [r["level_typeI"] for r in cpp_rows]
    lvl_iii = [r["level_typeIII"] for r in cpp_rows]
    seg3 = [r["carry_seg_L3"] for r in cpp_rows]
    ring3 = [r["carry_ring_L3"] for r in cpp_rows]
    ring2 = [r["carry_ring_L2"] for r in cpp_rows]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.0, 2.75))

    x = np.arange(len(primes))
    w = 0.28
    ax1.bar(
        x - w / 2,
        lvl_i,
        width=w,
        color="#2b83ba",
        edgecolor="#111111",
        linewidth=0.6,
        label=r"Type-I & II $\varphi_{\omega_I}$: level $= p + 1$ (Thm. 4a)",
    )
    ax1.bar(
        x + w / 2,
        lvl_iii,
        width=w,
        color="#fdae61",
        edgecolor="#111111",
        linewidth=0.6,
        label=r"Type-III $\varphi_{\omega_{III}}$: level $= 3$ (const.)",
    )
    for xi, v1, v3 in zip(x, lvl_i, lvl_iii):
        ax1.text(xi - w / 2, v1 + 0.14, str(v1), ha="center", va="bottom", fontsize=8.5, fontweight="bold")
        ax1.text(xi + w / 2, v3 + 0.14, str(v3), ha="center", va="bottom", fontsize=8.5, fontweight="bold")
    ax1.set_xticks(x)
    ax1.set_xticklabels([f"$p = {p}$" for p in primes])
    ax1.set_ylim(0, 7.4)
    ax1.set_ylabel(r"Exact diagonal Clifford level $k$")
    ax1.set_title(r"(a) 3-Cocycle Wavefunction Level Separation")
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92, edgecolor="#cccccc")

    w2 = 0.24
    ax2.bar(
        x - w2,
        seg3,
        width=w2,
        color="#1b7837",
        edgecolor="#111111",
        linewidth=0.6,
        label=r"Open segment $L \geq 2$: level $= p$",
    )
    ax2.bar(
        x,
        ring3,
        width=w2,
        color="#762a83",
        edgecolor="#111111",
        linewidth=0.6,
        label=r"Simple cycle $L \geq 3$: level $= p$",
    )
    ax2.bar(
        x + w2,
        ring2,
        width=w2,
        color="#d7191c",
        edgecolor="#111111",
        linewidth=0.6,
        label=r"2-gon ring $L = 2$: level $= p - 1$",
    )
    for xi, a, b, c in zip(x, seg3, ring3, ring2):
        ax2.text(xi - w2, a + 0.12, str(a), ha="center", va="bottom", fontsize=8.0)
        ax2.text(xi, b + 0.12, str(b), ha="center", va="bottom", fontsize=8.0)
        ax2.text(xi + w2, c + 0.12, str(c), ha="center", va="bottom", fontsize=8.0)
    ax2.set_xticks(x)
    ax2.set_xticklabels([f"$p = {p}$" for p in primes])
    ax2.set_ylim(0, 6.6)
    ax2.set_ylabel(r"Exact diagonal Clifford level $k$")
    ax2.set_title(r"(b) 1D Else--Nayak Carry Saturation (Thm. 5d)")
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92, edgecolor="#cccccc")

    fig.tight_layout(pad=0.8)
    fig.savefig(FIG_DIR / "fig2_tqd_clifford_scaling.pdf", bbox_inches="tight")
    plt.close(fig)


def fig3_qgt_sre_geometry(data: dict[str, Any]) -> None:
    """Figure 3: Exact QGT Covariance Matrix (Thm. 6a-6b) and Renyi-alpha SRE Curve (Thm. 6c)."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.0, 2.85), gridspec_kw={"width_ratios": [1.05, 1.25]})

    obs = [
        [i % 3 for i in range(9)],
        [(i % 3) ** 2 for i in range(9)],
        [((i % 3) + (i // 3)) % 3 for i in range(9)],
        [(((i % 3) + 2 * (i // 3)) % 3) ** 2 for i in range(9)],
    ]
    cov = np.cov(np.array(obs, dtype=float), bias=True)
    im = ax1.imshow(cov, cmap="YlGnBu", vmin=0.0, vmax=3.0)
    labels = [r"$x_0$", r"$x_0^2$", r"$x_0{+}x_1$", r"$(x_0{+}2x_1)^2$"]
    ax1.set_xticks(range(4))
    ax1.set_yticks(range(4))
    ax1.set_xticklabels(labels, rotation=22, ha="right")
    ax1.set_yticklabels(labels)
    ax1.grid(False)
    for i in range(4):
        for j in range(4):
            val = cov[i, j]
            txt = f"{val:.2f}" if abs(val) > 1e-9 else "0"
            ax1.text(
                j,
                i,
                txt,
                ha="center",
                va="center",
                color="white" if val > 1.7 else "#111111",
                fontsize=8.5,
                fontweight="bold",
            )
    cbar = fig.colorbar(im, ax=ax1, fraction=0.046, pad=0.04)
    cbar.set_label(r"$g_{ab} = \mathrm{Cov}(h_a, h_b)$")
    ax1.set_title(r"(a) QGTL Fubini--Study Metric ($\Omega_{ab} \equiv 0$)")

    alphas = np.linspace(0.25, 4.5, 250)
    m_vals = []
    for a in alphas:
        if abs(a - 1.0) < 1e-6:
            m_vals.append(1.75)
        else:
            m_vals.append(math.log2((1.0 + 28.0 * (2.0 ** (-2.0 * a))) / 8.0) / (1.0 - a))

    m2_exact = data["engines"]["eshkol"]["checks"]["SRE_M2_CCZ2"]["computed"]
    dm2_exact = data["engines"]["eshkol"]["checks"]["SRE_DM2_DALPHA"]["computed"]
    m2_moon = data["engines"]["moonlab"]["sre_m2_invariance"]["m2_4q_encoded"]
    m2_c11 = data["engines"]["c11"]["sre_m2_invariance"]["m2_5q"]

    ax2.plot(
        alphas,
        m_vals,
        color="#2166ac",
        linewidth=1.8,
        label=r"$M_\alpha(|\mathrm{CCZ}_2\rangle) = M_\alpha(V_{\mathrm{Radon}}|\mathrm{CCZ}_2\rangle)$",
    )
    tan_x = np.linspace(1.15, 2.85, 40)
    tan_y = m2_exact + dm2_exact * (tan_x - 2.0)
    ax2.plot(
        tan_x,
        tan_y,
        "--",
        color="#d7191c",
        linewidth=1.3,
        label=rf"Eshkol AD tangent ($M'_2 = {dm2_exact:.4f}$)",
    )
    ax2.scatter(
        [2.0, 2.0, 2.0],
        [m2_exact, m2_moon, m2_c11],
        s=[70, 35, 16],
        c=["#1b7837", "#fdae61", "#111111"],
        zorder=5,
        label=rf"3q/4q/5q exact: $\log_2(32/11) \approx {m2_exact:.4f}$",
    )
    ax2.set_xlabel(r"R\'enyi index $\alpha$")
    ax2.set_ylabel(r"Stabilizer R\'enyi Entropy $M_\alpha$ (bits)")
    ax2.set_title(r"(b) Exact SRE Invariance (C11, Moonlab, Eshkol)")
    ax2.set_ylim(1.15, 2.15)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92, edgecolor="#cccccc")

    fig.tight_layout(pad=0.8)
    fig.savefig(FIG_DIR / "fig3_qgt_sre_geometry.pdf", bbox_inches="tight")
    plt.close(fig)


def fig4_qrng_tqd_born_spectrum(data: dict[str, Any]) -> None:
    """Figure 4: QRNG 100k-shot Born-rule dual-basis interference spectrum of Z_3 Type-I TQD state."""
    probs = []
    for k in range(27):
        k0, k1, k2 = k % 3, (k // 3) % 3, (k // 9) % 3
        re = 0.0
        im = 0.0
        for a in range(3):
            for b in range(3):
                for c in range(3):
                    carry = (b + c) // 3
                    ang = 2.0 * math.pi * (a * carry - (k0 * a + k1 * b + k2 * c)) / 3.0
                    re += math.cos(ang)
                    im += math.sin(ang)
        probs.append((re * re + im * im) / 729.0)

    l1_err = data["engines"]["qrng"]["tqd_z3_dual_basis_shots"]["l1_err"]
    chi2 = data["engines"]["qrng"]["radon_7q_magic_shots"]["chi2_df7"]

    fig, ax = plt.subplots(figsize=(7.0, 2.35))
    ks = np.arange(27)
    ax.bar(
        ks,
        probs,
        width=0.72,
        color="#4575b4",
        edgecolor="#111111",
        linewidth=0.5,
        label=r"Exact dual-basis Born probabilities $|\langle k | H^{\otimes 3} | \psi_{\omega_I} \rangle|^2$",
    )
    ax.axhline(
        1.0 / 27.0,
        color="#d73027",
        linestyle="--",
        linewidth=1.1,
        label=r"Uniform baseline $1/27$ (stabilizer contrast)",
    )
    ax.set_xticks(ks[::2])
    ax.set_xlabel(r"Dual-basis outcome index $k = k_0 + 3 k_1 + 9 k_2 \in \{0,\dots,26\}$")
    ax.set_ylabel(r"Born probability $P(k)$")
    ax.set_title(
        rf"$\mathbb{{Z}}_3$ Type-I TQD Dual-Basis Magic Interference Spectrum (QRNG $10^5$ shots: $L_1 = {l1_err:.4f}$; 7q Radon $\chi^2_7 = {chi2:.2f}$)"
    )
    ax.legend(loc="upper right", frameon=True, framealpha=0.92, edgecolor="#cccccc")

    fig.tight_layout(pad=0.7)
    fig.savefig(FIG_DIR / "fig4_qrng_tqd_born_spectrum.pdf", bbox_inches="tight")
    plt.close(fig)


def generate_social_preview_png() -> None:
    """Render a crisp 1280x640 PNG social preview card for GitHub (Build Standard A26)."""
    MEDIA_DIR.mkdir(parents=True, exist_ok=True)
    fig = plt.figure(figsize=(12.8, 6.4), dpi=100)
    ax = fig.add_axes((0.0, 0.0, 1.0, 1.0))
    ax.set_xlim(0, 1280)
    ax.set_ylim(0, 640)
    ax.axis("off")
    ax.set_facecolor("#0b1220")
    fig.patch.set_facecolor("#0b1220")

    from matplotlib.patches import FancyBboxPatch

    ax.add_patch(FancyBboxPatch((44, 44), 1192, 552, boxstyle="round,pad=0,rounding_size=18", facecolor="#0f172a", edgecolor="#3b82f6", linewidth=2.0, alpha=0.95))
    ax.text(84, 535, "LEAN 4.35.0 (0 MATHLIB, 0 SORRY)  ·  23 PALOMAR TARGETS  ·  10 POLYGLOT ENGINES", color="#93c5fd", fontsize=14, fontweight="bold", family="sans-serif")
    ax.text(84, 455, "Clifford–Radon Stabilizers", color="#ffffff", fontsize=40, fontweight="bold", family="sans-serif")
    ax.text(84, 400, "Finite-Field Radon Universality, Exact Modulo-3 Ancilla Complexity,", color="#cbd5e1", fontsize=19, family="sans-serif")
    ax.text(84, 366, "Canonical Type-I TQD Obstructions & Quantum Geometry", color="#cbd5e1", fontsize=19, family="sans-serif")

    cards = [
        (84, "#22c55e", "#4ade80", "23 / 23", "Palomar Targets", "3 standard axioms only"),
        (366, "#38bdf8", "#38bdf8", "10 / 10", "Polyglot Engines", "Rust Zig C11 C++23 ASM Py"),
        (648, "#f472b6", "#f472b6", "p mod 3", "Exact CCZ Dichotomy", "r_ab = 3 (p=1) vs 4 (else)"),
        (930, "#fbbf24", "#fbbf24", "20 Seeds", "CBMC + TLA+ + Stats", "8/8 mutation · 19/19 DOIs"),
    ]
    for cx, ec, tc, big, title, sub in cards:
        ax.add_patch(FancyBboxPatch((cx, 165), 262, 130, boxstyle="round,pad=0,rounding_size=12", facecolor="#111827", edgecolor=ec, linewidth=2.0))
        ax.text(cx + 20, 248, big, color=tc, fontsize=26, fontweight="bold", family="sans-serif")
        ax.text(cx + 20, 212, title, color="#f1f5f9", fontsize=13.5, fontweight="bold", family="sans-serif")
        ax.text(cx + 20, 184, sub, color="#94a3b8", fontsize=11, family="sans-serif")

    ax.text(84, 92, "Alexander Stephen Donahue  ·  ORCID 0009-0006-8168-9648  ·  github.com/0thernes/clifford-radon-stabilizers (v1.1.0)", color="#94a3b8", fontsize=13.5, family="sans-serif")
    fig.savefig(MEDIA_DIR / "social-preview.png", dpi=100, facecolor="#0b1220")
    plt.close(fig)


def main() -> int:
    FIG_DIR.mkdir(parents=True, exist_ok=True)
    data = json.loads(DATA_PATH.read_text(encoding="utf-8"))
    configure_style()
    fig1_mod3_phase_transition(data)
    fig2_tqd_clifford_scaling(data)
    fig3_qgt_sre_geometry(data)
    fig4_qrng_tqd_born_spectrum(data)
    generate_social_preview_png()
    print(f"Generated 4 publication-grade vector PDF figures in {FIG_DIR} + social-preview.png in {MEDIA_DIR}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
