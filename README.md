# Clifford–Radon Stabilizers

Finite-field Radon universality, exact modulo-3 arithmetic ancilla phase transitions, topological cohomology obstructions, and quantum geometry for prime-dimensional Clifford-hierarchy stabilizer ($X\mathcal{C}_d^{(k)}$) codes.

[![CI](https://github.com/0thernes/clifford-radon-stabilizers/actions/workflows/ci.yml/badge.svg)](https://github.com/0thernes/clifford-radon-stabilizers/actions/workflows/ci.yml)
[![Pages](https://github.com/0thernes/clifford-radon-stabilizers/actions/workflows/pages.yml/badge.svg)](https://0thernes.github.io/clifford-radon-stabilizers/)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0%20%7C%200%20sorry%20%7C%20929%20decls-166534.svg)](lean/VerifyAllDecls.lean)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20choice%20%7C%20Quot.sound-1e3a8a.svg)](lean/VerifyAxioms.lean)
[![Polyglot Engines](https://img.shields.io/badge/Polyglot%20Engines-10%2F10%20PASS-0f5b8e.svg)](data/cross_engine_verification.json)
[![Mutation Kill Rate](https://img.shields.io/badge/Mutation%20Tests-9%2F9%20(100%25)-15803d.svg)](engines/python/mutation_test.py)
[![License: Apache-2.0 / CC-BY-4.0](https://img.shields.io/badge/License-Apache--2.0%20%2F%20CC--BY--4.0-475569.svg)](LICENSE)
[![Project Status: Active](https://www.repostatus.org/badges/latest/active.svg)](https://www.repostatus.org/#active)

![Clifford–Radon Stabilizers Overview](docs/media/social-preview.svg)

> **Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA` · ORCID [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · `0_0@0thernes.art`)
> **Interactive Observatory & Proof Blueprint:** [https://0thernes.github.io/clifford-radon-stabilizers/](https://0thernes.github.io/clifford-radon-stabilizers/)
> **Frozen Manuscript PDF (`v1.1.0`):** [`dist/clifford_radon_stabilizers.pdf`](dist/clifford_radon_stabilizers.pdf) · **arXiv Source Bundle:** [`dist/arxiv_submission.tar.gz`](dist/arxiv_submission.tar.gz)
> **Supported Platforms & Locale:** Linux (`x86_64`), Windows (`x86_64`), macOS (`arm64`/`x86_64`) · Locale `en-US`

---

## Headline Results Resolved in a Linked Chain

Building directly on the prime-qudit $X\mathcal{C}_d^{(k)}$ Clifford-hierarchy stabilizer formalism of Fechisin et al. (`arXiv:2610.00464v1`), this repository proves and cross-verifies six interlocking mathematical pillars (mapped 1-to-1 in [`lean/STATEMENT_FIDELITY.md`](lean/STATEMENT_FIDELITY.md)):

| Pillar | Theorems | Headline Result | Status | Lean Targets |
| :--- | :--- | :--- | :--- | :--- |
| **1. $p$-Adic Drops & CGK Lift** | T1a–T1d | $p$-scaling & orbit-sum drop by $p-1$; hyperplane Radon drops by $(p-1)(\ell-1)$; constructive Newton–binomial CGK lift | `[LEAN-6K]` `[EXACT-COMP]` | `prove_t1a`–`prove_t1d` |
| **2. Conjecture B.5 Universality** | T2a–T2c | **Constructive converse of Conjecture B.5 (Eqs. 118–119):** every $\varphi \in \mathcal{C}_d^{(L),\ell}$ decomposes on-site over $\mathbb{P}^{\ell-1}(\mathbb{F}_p)$ with $r = \frac{p^\ell-1}{p-1}-\ell$ ancillas and zero affine shifts | `[LEAN-6K]` `[EXACT-COMP]` | `prove_t2a`–`prove_t2c` |
| **3. Exact Ancilla Dichotomy & Mod-3 Transition** | T3a–T3g | Qubit $r_{\mathrm{ab}}(C^{\ell-1}Z) = 2^\ell - 1 - \ell$; universal 6-qudit non-abelian $\mathrm{CCZ}_p$ stabilizer construction (upper bound $r_{\mathrm{nonab}}(\mathrm{CCZ}_p) \le 3$ for **all** primes $p$; non-abelian lower bound for $<3$ ancillas not formalized); **complete exact abelian dichotomy for ALL primes $p$ (incl. affine shifts):** $r_{\mathrm{ab}}(\mathrm{CCZ}_p) = 3$ via $\mathrm{DFT}_3$ iff $p \equiv 1 \pmod 3$, vs. $r_{\mathrm{ab}}(\mathrm{CCZ}_p) = 4$ for $p=2$ ($\mathbb{Z}/8\mathbb{Z}$), $p=3$ ($\mathbb{Z}/9\mathbb{Z}$ cubic inclusion–exclusion), and all $p \equiv 2 \pmod 3$ ($p \ge 5$ polarization) | `[LEAN-6K]` `[EXACT-COMP]` | `prove_t3a`–`prove_t3g` |
| **4. Canonical Type-I TQD Level** | T4 | Canonical Type-I Dijkgraaf–Witten tetrahedron phase $\varphi_{\omega_I}(a,b,c) = \frac{a}{p}\lfloor(b+c)/p\rfloor$ lies at **exact** Clifford level $p + 1$ (vs. Type-III constant level $3$) | `[LEAN-6K]` `[EXACT-COMP]` | `prove_t4` |
| **5. 1D Else–Nayak SPT Obstruction** | T5a–T5d | Universal exponent-$p$ collapse ($U^p = I$), on-site linear phase stripping, and Type-I/II boundary-anomaly vanishing for $1 \le k \le p-1$; sharp carry SPT saturation at $k = p$ (plus exact $L=2$ 2-gon cancellation to $p-1$) | `[LEAN-6K]` `[EXACT-COMP]` | `prove_t5a`–`prove_t5d` |
| **6. Quantum Geometry & Magic** | T6a–T6c | Deformed Radon QGT equals exact uniform discrete covariance with **identically zero Berry curvature** ($\Omega_{ab} \equiv 0$) and PSD metric; affine lifts preserve all Weyl $2\alpha$-moments & Stabilizer Rényi Entropy ($M_2(|\mathrm{CCZ}_2\rangle) = \log_2(32/11)$) | `[LEAN-6K]` `[NUMERICAL]` | `prove_t6a`–`prove_t6c` |
| **Explicit Boundary** | Conj. V.4 | General 2D bulk topological phase lower bound for arbitrary alternative Hamiltonians in the $\mathcal{D}^{\omega_I}(\mathbb{Z}_p^n)$ phase | `[OPEN]` | Explicitly unclaimed |

Fechisin et al. obtain the necessary form of a state (Eq. 117) from their Theorem IV.8. The construction here supplies the converse through the on-site phase decomposition of Eq. 119 and the abelian stabilizer lift of Eq. 118. Lean proves the monomial action over an abstract PhaseRing. Interpreting that action on complex Hilbert space uses the representation argument. [Original conjecture](https://arxiv.org/html/2610.00464v1#A2.E119) [Formal representation and scope](lean/STATEMENT_FIDELITY.md)

---

## Quickstart

Clone the repository and reproduce the formal Lean 4 proofs and 10-engine polyglot verification suite from scratch:

```bash
git clone https://github.com/0thernes/clifford-radon-stabilizers.git
cd clifford-radon-stabilizers

# 1. Machine-check all 23 Palomar targets + 6 non-vacuity + 8 adversarial refutations (37/37 + 929/929 sweep)
cd lean
lake build
lake build CliffordRadon.NonVacuity CliffordRadon.AdversarialTests
lake env lean VerifyAxioms.lean
lake env lean VerifyAllDecls.lean
lake env leanchecker --fresh PalomarSolution
cd ..

# 2. Run all 10 polyglot differential verification engines + TLA+ + 20-seed stats study
python engines/python/run_all_engines.py
python scripts/check_tla_model.py
python scripts/run_stats_study.py
```

Or run the entire clean-clone pipeline via [`justfile`](justfile):

```bash
just reproduce
```

---

## Usage & Examples

Run the standalone quickstart script exercising Conjecture B.5 Eq. (119), the modulo-3 $\mathrm{DFT}_3$ collapse, and canonical Type-I TQD level verification:

```bash
python examples/quickstart_radon.py
```

Error-handling example (invalid composite qudit dimension `p=4` raises `ValueError`, verified in `engines/python/test_oracle.py`):

```python
from fractions import Fraction
from engines.python.clifford_radon_oracle import exact_clifford_level

try:
    exact_clifford_level([Fraction(0)] * 4, p=4, ell=1)
except ValueError as err:
    print(f"Rejected non-prime dimension: {err}")
```

Run individual native verification engines in JSON mode:

```bash
# Rust (#![forbid(unsafe_code)])
cd engines/rust && cargo test --release && cargo run --release -- --json && cd ../..

# Zig 0.17 exact i128 Q/Z engine
cd engines/zig && zig build test && zig build run -- --json && cd ../..

# Symbolic CBMC memory-safety & arithmetic check (Linux/WSL with cbmc installed)
cbmc --z3 -DCBMC engines/c11/fuzz_radon.c --bounds-check --pointer-check --signed-overflow-check --unwind 12 --unwinding-assertions

# Moonlab WASM v1.2.1 circuit & stabilizer verifier
node engines/quantum/moonlab_radon_verify.mjs --json

# Native Eshkol v1.3.6-evolve LLVM AD (auto-falls back to exact Python Taylor-jet dual numbers)
python engines/eshkol/run_eshkol.py --json
```

---

## 10-Engine Polyglot Verification Matrix

| # | Engine | Language / Runtime | Verified Evidence |
| :-: | :--- | :--- | :--- |
| 1 | **Lean 4 Core + Palomar Contract** | Lean `4.35.0` (0 Mathlib) | **37 / 37** named + **929 / 929** exhaustive decl sweep strictly in `[propext, Classical.choice, Quot.sound]`, 0 `sorry` |
| 2 | **Rust Exact Verifier** | Rust `1.94.1` (`#![forbid(unsafe_code)]`) | 5/5 suites (incl. $p=2,3$ 4-ancilla), 1,000 random property cases, exhaustive $p \le 11$, 0 clippy warnings |
| 3 | **Zig Exact Verifier** | Zig `0.17.0` (`i128` $\mathbb{Q}/\mathbb{Z}$) | 3/3 unit suites + CLI cross-check of Radon Eq. (119), DFT-3, and Type-I TQD |
| 4 | **ISO C11 + CBMC + TLA+** | C11 (`-Wall -Wextra -Werror`, ASan+UBSan, CBMC) | 6q ($d=64$), 6qt ($d=729$), 7q ($d=128$), SRE $\log_2(32/11)$, 100k fuzz err `0.0`, CBMC clean, TLA+ 24/24 states |
| 5 | **C++23 Cohomology Engine** | C++23 (`-Wall -Wextra -Werror`) | Exhaustive $H^3(\mathbb{Z}_p^3, U(1))$ Type-I/II/III 3-cocycle pentagons & carry SPT ($L=2,3$) |
| 6 | **x86-64 NASM Assembly** | NASM `2.16.03` (Win64 + ELF64 `.note.GNU-stack`) | Hardware FWHT Walsh parity bit-for-bit == ISO C11 across $\ell = 2\dots 16$ ($65,536$ states) |
| 7 | **Python Exact Oracle** | Python `3` (`Fraction`, `pytest`, `Hypothesis`) | 32/32 tests (`1,000`-example Hypothesis); **9/9 (100.0%) mutation kill rate**; 0 ruff / 0 mypy errors |
| 8 | **Moonlab WASM v1.2.1** | Vendored MIT WASM + Node.js | 7-qubit Radon $T/T^\dagger$ synthesis fidelity `1.000000000000000`; 6-qubit $\|[g_0,g_1]\|=2.0$ |
| 9 | **QGTL Differential Geometry** | Vendored MIT C library | Fubini–Study error $\le 1.33\times 10^{-15}$, Berry curvature `0.0`, closed-loop holonomy error `1.33e-15` |
| 10 | **QRNG (20-Seed Study) & Eshkol** | Vendored MIT C + Eshkol `v1.3.6-evolve` | 20-seed Holm study ($H_1,H_2$ $p_{\mathrm{Holm}}=3.0\times 10^{-4}$; $H_0$ $p_{\mathrm{Holm}}=0.695$; 10k neg-ctrl); AD err $\le 2.78\times 10^{-16}$ |

---

## Verbatim Lean 4.35.0 `#print axioms` Output

Enforced line-for-line in CI by [`scripts/check_readme_axioms.py`](scripts/check_readme_axioms.py) alongside the exhaustive 929-declaration sweep in [`lean/VerifyAllDecls.lean`](lean/VerifyAllDecls.lean):

```text
'CliffordRadon.Palomar.prove_t1a' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordRadon.Palomar.prove_t1b' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordRadon.Palomar.prove_t1c' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordRadon.Palomar.prove_t1d' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordRadon.Palomar.prove_t2a' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordRadon.Palomar.prove_t2b' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordRadon.Palomar.prove_t2c' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordRadon.Palomar.prove_t3a' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordRadon.Palomar.prove_t3b' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordRadon.Palomar.prove_t3c' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordRadon.Palomar.prove_t3d' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordRadon.Palomar.prove_t3e' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordRadon.Palomar.prove_t3f' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordRadon.Palomar.prove_t3g' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordRadon.Palomar.prove_t4' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordRadon.Palomar.prove_t5a' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordRadon.Palomar.prove_t5b' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordRadon.Palomar.prove_t5c' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordRadon.Palomar.prove_t5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordRadon.Palomar.prove_t6a' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordRadon.Palomar.prove_t6b' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordRadon.Palomar.prove_t6c' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordRadon.Palomar.prove_all_clifford_radon_theorems' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordRadon.faithfulMomentRing_chi_nontriv' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordRadon.nonvacuity_pillar1_orbit_and_cgk' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordRadon.nonvacuity_pillar2_conjecture_B5' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordRadon.nonvacuity_pillar3_ancilla_transition' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordRadon.nonvacuity_pillar4_5_tqd_and_spt' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordRadon.nonvacuity_pillar6_qgt_and_sre' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordRadon.refute_tqd_p2_in_level2' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordRadon.refute_tqd_p3_in_level3' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordRadon.refute_ccz2_3ancilla' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordRadon.refute_ccz3_3ancilla' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordRadon.refute_ccz5_3ancilla' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordRadon.refute_qubit_ccz_trivial_direction' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordRadon.refute_carry_p2_open_constant' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordRadon.refute_nonabelian_ccz_commutes_p2' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## Limitations, Epistemic Boundaries & AI Disclosure

- **Explicit Open Boundary (`[OPEN]`):** General 2D bulk topological phase equivalence (Conjecture V.4 / Conjecture I.2 of Fechisin et al.) is NOT claimed proved beyond our canonical Type-I TQD wavefunction lower bound (Theorem 4) and 1D Else–Nayak boundary-anomaly obstruction (Theorem 5). See [`CLAIMS.md`](CLAIMS.md), [`LIMITATIONS.md`](LIMITATIONS.md), [`ERRATA.md`](ERRATA.md), and [`DEVIATIONS.md`](DEVIATIONS.md).
- **Zero Hardware or Peer-Review Fabrication:** Moonlab, QGTL, and QRNG run deterministic classical CPU simulations; no physical quantum processor, hardware entropy, GPU speedup, external DOI, or peer-reviewed journal status is claimed.
- **AI-Assistance Disclosure:** Directed, reviewed, and audited by Alexander Stephen Donahue with AI-assisted formalization and engineering (Antigravity / Gemini). Every mathematical theorem is independently checked by the Lean 4.35.0 kernel strictly under `[propext, Classical.choice, Quot.sound]` (`929/929` declarations), all 19 citations are bijectively live-verified non-retracted against Crossref/arXiv (`data/citation_audit.json`), and all computations are reproducible from source.

---

## Documentation, Citation & Licensing

- **Documentation:** [`REPLICATION.md`](REPLICATION.md) · [`HARDENING_LOG.md`](HARDENING_LOG.md) · [`HARDENING_INDEX.md`](HARDENING_INDEX.md) · [`lean/STATEMENT_FIDELITY.md`](lean/STATEMENT_FIDELITY.md) · [`docs/faq.md`](docs/faq.md) · [`docs/glossary.md`](docs/glossary.md) · [`docs/architecture.md`](docs/architecture.md) · [`docs/preregistration.md`](docs/preregistration.md) · [`docs/operations.md`](docs/operations.md)
- **First-Party Code:** Apache License 2.0 ([`LICENSE`](LICENSE))
- **Manuscript, Figures & Documentation:** CC-BY-4.0 ([`LICENSE-DOCS`](LICENSE-DOCS))
- **Third-Party Vendored Libraries (`third_party/`):** MIT License ([`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md))
- **Citation Metadata:** [`CITATION.cff`](CITATION.cff) · [`codemeta.json`](codemeta.json) · [`formalization.yaml`](formalization.yaml) · [`repo.yaml`](repo.yaml)
