# Changelog

All notable changes to **Clifford–Radon Stabilizers** are documented in this file following [Keep a Changelog](https://keepachangelog.com/en/1.1.0/) and [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [1.0.0] - 2026-11-27

### Added
- **Zero-Mathlib Lean 4.35.0 Formalization (`lean/`):** 7 core library modules proving all 19 headline theorems (`T1a`–`T6c`) plus master conjunction (`ALL`), 20 Palomar Comparator targets (`Challenge.lean`, `PalomarChallenge.lean`, `Solution.lean`, `PalomarSolution.lean`, `comparator.json`), 5 concrete non-vacuity witnesses (`CliffordRadon/NonVacuity.lean`), 8 adversarial negative refutations (`CliffordRadon/AdversarialTests.lean`), and 33/33 `#print axioms` audit (`VerifyAxioms.lean`) strictly within `[propext, Classical.choice, Quot.sound]`.
- **10-Engine Polyglot Verification Suite (`engines/`):** Rust 1.94 (`#![forbid(unsafe_code)]`), Zig 0.17 (`i128`), ISO C11 (full statevector 6-qubit/6-qutrit/7-qubit, SRE $M_2 = \log_2(32/11)$, 100k fuzz), C++23 ($H^3(\mathbb{Z}_p^3, U(1))$ 3-cocycle pentagons & carry SPT), x86-64 NASM Assembly (FWHT Walsh parity up to $\ell = 16$), Python 3 exact `Fraction` oracle + `Hypothesis` + 8/8 (100%) mutation testing, Moonlab WASM v1.2.1, QGTL, QRNG, and native Eshkol v1.3.6-evolve LLVM automatic differentiation.
- **Publication-Grade AMS-LaTeX White Paper (`paper/main.tex`):** Compiled with Tectonic 0.17.0 (0 warnings, 0.00pt overfull/underfull hboxes), 4 vector PDF figures, 19/19 live-verified non-retracted citations (`data/citation_audit.json`), standalone arXiv tarball (`dist/arxiv_submission.tar.gz`), and frozen PDF (`dist/clifford_radon_stabilizers.pdf`).
- **Interactive Proof Blueprint & WCAG 2.2 AA Observatory (`docs/`):** Searchable theorem index with SVG DAG (`docs/blueprint/`) and strict-CSP GitHub Pages observatory (`docs/index.html`).
- **Cryptographic Integrity & Hardening:** LF-normalized `MANIFEST.sha256`, `data/MANIFEST.sha256`, RFC 3161 DigiCert `.tsr` and OpenTimestamps `.ots` proofs, and 3 full Build Standard v1.2.0 + Playbook v1.3 hardening cycles recorded in `HARDENING_LOG.md`.
