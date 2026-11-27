# Replication Protocol (`REPLICATION.md`)

Any independent researcher can reproduce every Lean 4 theorem, all 10 polyglot verification engines, all 4 vector PDF figures, the compiled AMS-LaTeX manuscript, the interactive Proof Blueprint, and the cryptographic SHA-256 manifest from a clean clone.

## Prerequisites

- **Lean 4:** `elan` with toolchain pinned in `lean/lean-toolchain` (`leanprover/lean4:v4.35.0`)
- **Native compilers:** Rust (`rustc 1.94+`, `cargo`), Zig (`0.17.0`), GCC/G++ (`-std=c11`, `-std=c++23`), NASM (`2.16+`)
- **Scripting & Quantum Stack:** Python `3.9+` (`pytest`, `hypothesis`, `matplotlib`), Node.js `20+` (for vendored Moonlab WASM), Tectonic `0.17+` (for LaTeX PDF), optional Eshkol `v1.3.6-evolve` (`eshkol-run`; automatic verified Python Taylor-jet dual-number fallback when absent)

## Exact Clean-Clone Reproduction Steps

```bash
git clone https://github.com/0thernes/clifford-radon-stabilizers.git
cd clifford-radon-stabilizers

# 1. Lean 4.35.0 formal proofs + strict axiom audit (33/33 declarations)
cd lean
lake build
lake build CliffordRadon.NonVacuity CliffordRadon.AdversarialTests
lake env lean VerifyAxioms.lean
cd ..

# 2. All 10 polyglot verification engines + differential cross-check
python engines/python/run_all_engines.py

# 3. Unit tests, clippy, Zig tests, Hypothesis property tests, and 100% mutation suite
cd engines/rust && cargo test --release && cargo clippy --all-targets -- -D warnings && cd ../..
cd engines/zig && zig build test && cd ../..
cd engines/python && pytest -v test_oracle.py && python mutation_test.py && cd ../..

# 4. Vector PDF figures, AMS-LaTeX manuscript, Proof Blueprint, and live citation audit
python scripts/generate_figures.py
cd paper && tectonic -X compile main.tex && cd ..
python scripts/build_blueprint.py
python scripts/check_citations.py

# 5. Cryptographic integrity check against frozen MANIFEST.sha256
sha256sum -c MANIFEST.sha256
```

## Independent Replication Log

| Date (UTC) | Replicator / Runner | Environment | Lean 33/33 | 10-Engine Diff | Mutation Kill | Citation Audit | Notes |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| 2026-11-27 | Author local clean verification | Windows 11 x86-64, Lean 4.35.0, Rust 1.94.1, Zig 0.17.0, GCC 16.1, NASM 2.16.03, Node 25.8, Eshkol 1.3.6-evolve, Tectonic 0.17.0 | PASS (0 sorry, 3 standard axioms) | PASS (10/10) | 8/8 (100.0%) | 19/19 non-retracted | Baseline release `v1.0.0` |
