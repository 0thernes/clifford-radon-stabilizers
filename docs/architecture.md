# Architecture Overview (`docs/architecture.md`)

## Layered Verification Architecture

1. **Formal Kernel Layer (`lean/`, Lean 4.35.0, zero Mathlib):**
   - `CliffordRadon.Basic` defines exact rational phases `QPhase` (`Q / Z`), finite-field vectors `Vec p ℓ`, recursive discrete-difference diagonal Clifford hierarchy `InDiagClifford`, abstract `PhaseRing`, `OnSiteStabOp`, and `MomentRing`.
   - Six mathematical pillar modules (`OrbitDrop`, `NewtonLift`, `RadonUniversality`, `AncillaSeparation`, `TQDObstruction`, `QuantumGeometry`) build strictly downward onto `Basic` with zero cyclic dependencies.
   - `Challenge.lean` isolates statement-only `Prop` specifications; `PalomarChallenge.lean` and `PalomarSolution.lean` implement the Palomar Comparator verification contract (`comparator.json`) for 6-kernel bubblewrap checking.
   - `NonVacuity.lean` and `AdversarialTests.lean` prove interface inhabitance (`one ≠ zero`, `F 1 = 1`) and negative boundary refutations; `VerifyAxioms.lean` audits all 33 declarations.

2. **Exact & Native Polyglot Layer (`engines/`):**
   - **Exact algebraic verifiers:** Rust (`#![forbid(unsafe_code)]`, `i128`), Zig 0.17 (`i128`), C++23 (`__int128` 3-cocycle pentagons), x86-64 NASM Assembly (FWHT Walsh parity bit-for-bit vs ISO C11), Python 3 exact `Fraction` oracle (`pytest` + `Hypothesis` + 8/8 mutation testing).
   - **Physical quantum simulation & geometry layer:** ISO C11 complex statevector verifier (`6q`, `6qt`, `7q`, SRE $M_2$, 100k fuzz), vendored Moonlab WASM v1.2.1 (`7q` Radon $T/T^\dagger$ synthesis, `6q` non-abelian stabilizers), vendored QGTL C library (`diffgeo_compute_fubini_study`, `diffgeo_compute_berry_curvature`, `diffgeo_compute_berry_phase`), vendored QRNG C library (`100k` Born-rule magic-state & $\mathbb{Z}_3$ TQD shots), and native Eshkol v1.3.6-evolve LLVM automatic differentiation.
   - **Differential harness (`engines/python/run_all_engines.py`):** Executes all 10 engines in JSON mode, cross-validates every shared numerical/algebraic quantity, and freezes verified reports to `data/`.

3. **Publication & Interactive Dissemination Layer (`paper/`, `docs/`, `dist/`):**
   - `scripts/generate_figures.py` renders 4 vector PDF figures directly from `data/cross_engine_verification.json`.
   - `paper/main.tex` compiles with Tectonic 0.17.0 (0 warnings, 0.00pt overfull/underfull hboxes) with 19/19 live-verified non-retracted citations (`scripts/check_citations.py`).
   - `scripts/build_blueprint.py` generates the searchable Lean Proof Blueprint (`docs/blueprint/`) and WCAG 2.2 AA strict-CSP Observatory (`docs/index.html`).
