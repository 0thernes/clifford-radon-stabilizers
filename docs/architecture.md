# Architecture Overview (`docs/architecture.md`)

## Layered Verification Architecture

1. **Formal Kernel Layer (`lean/`, Lean 4.35.0, zero Mathlib):**
   - `CliffordRadon.Basic` defines exact rational phases `QPhase` (`Q / Z`), finite-field vectors `Vec p ℓ`, recursive discrete-difference diagonal Clifford hierarchy `InDiagClifford`, abstract `PhaseRing`, `OnSiteStabOp`, and `MomentRing`.
   - Six mathematical pillar modules (`OrbitDrop`, `NewtonLift`, `RadonUniversality`, `AncillaSeparation`, `TQDObstruction`, `QuantumGeometry`) build strictly downward onto `Basic` with zero cyclic dependencies.
   - `Challenge.lean` isolates statement-only `Prop` specifications (`22` theorems + master conjunction); `PalomarChallenge.lean` and `PalomarSolution.lean` implement the Palomar Comparator verification contract (`comparator.json`, `23` targets) for 6-kernel bubblewrap checking, mapped line-for-line in `lean/STATEMENT_FIDELITY.md` and `formalization.yaml`.
   - `NonVacuity.lean` and `AdversarialTests.lean` prove nontrivial interface inhabitance (`faithfulPhaseRing` with `one ≠ zero`, `faithfulMomentRing` $\mathbb{Z}[\mathbb{Q}/\mathbb{Z}]$ with `F(chi 0) = 1 ∧ chi(1/2) ≠ chi 0`, and `ccz2_strict_level3`) and 8 negative boundary refutations; `VerifyAxioms.lean` audits all 37 exported declarations and `VerifyAllDecls.lean` performs an exhaustive `Lean.collectAxioms` sweep across every module declaration.

2. **Exact & Native Polyglot Layer (`engines/`):**
   - **Exact algebraic verifiers:** Rust (`#![forbid(unsafe_code)]`, `i128`, incl. `p=2` and `p=3` 4-ancilla witnesses), Zig 0.17 (`i128`), C++23 (`__int128` 3-cocycle pentagons), x86-64 NASM Assembly (FWHT Walsh parity bit-for-bit vs ISO C11, `.note.GNU-stack`), Python 3 exact `Fraction` oracle (`pytest` + `1,000`-example derandomized `Hypothesis` + `9/9 = 100%` mutation testing).
   - **Formal software & protocol layer:** Symbolic CBMC bounded model checking (`engines/c11/fuzz_radon.c`, `--bounds-check --pointer-check --signed-overflow-check`) and finite-state TLA+ protocol verification (`lean/formal_model/RadonProtocol.tla` + `scripts/check_tla_model.py`, 24/24 reachable states + negative sign-mutant verification).
   - **Physical quantum simulation, geometry & statistical calibration layer:** ISO C11 complex statevector verifier (`6q`, `6qt`, `7q`, SRE $M_2$, 100k fuzz), vendored Moonlab WASM v1.2.1 (`7q` Radon $T/T^\dagger$ synthesis, `6q` non-abelian stabilizers), vendored QGTL C library (`diffgeo_compute_fubini_study`, `diffgeo_compute_berry_curvature`, `diffgeo_compute_berry_phase`), vendored QRNG C library (128-state codeword sampler + 10k 1-bit-flip negative control + pre-registered 20-seed Holm–Bonferroni study in `data/stats_study.json`), and native Eshkol v1.3.6-evolve LLVM automatic differentiation.
   - **Differential harness (`engines/python/run_all_engines.py`):** Detects stale compiled binaries via source `mtime`, executes all 10 engines in JSON mode, cross-validates every shared numerical/algebraic quantity, and freezes verified reports to `data/`.

3. **Publication & Interactive Dissemination Layer (`paper/`, `docs/`, `dist/`):**
   - `scripts/generate_figures.py` renders 4 vector PDF figures and `docs/media/social-preview.png` directly from `data/cross_engine_verification.json`.
   - `paper/main.tex` compiles with Tectonic 0.17.0 (0 warnings, 0.00pt overfull/underfull hboxes) with 19/19 bijective live-verified non-retracted citations (`scripts/check_citations.py`).
   - `scripts/build_blueprint.py` generates the searchable 23-target Lean Proof Blueprint (`docs/blueprint/`) and WCAG 2.2 AA strict-CSP Observatory (`docs/index.html`).
   - `scripts/stamp_timestamps.py` anchors `MANIFEST.sha256` with OpenSSL-verified DigiCert RFC 3161 (`.tsr`) and 3-calendar OpenTimestamps (`.ots`) proofs plus negative tamper verification.
