# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue

set shell := ["bash", "-euo", "pipefail", "-c"]
set windows-shell := ["powershell.exe", "-NoProfile", "-Command"]

# Show available recipes
default:
    @just --list

# Build Lean 4.35.0 proofs and audit all 33 axiom prints
lean:
    cd lean && lake build && lake build CliffordRadon.NonVacuity CliffordRadon.AdversarialTests && lake env lean VerifyAxioms.lean

# Run all 10 polyglot verification engines and cross-check differential agreement
verify:
    python engines/python/run_all_engines.py

# Run pytest + Hypothesis property-based tests and 100% mutation testing
test:
    cd engines/python && pytest -v test_oracle.py && python mutation_test.py
    cd engines/rust && cargo test --release && cargo clippy --all-targets -- -D warnings
    cd engines/zig && zig build test

# Regenerate vector PDF figures, compile AMS-LaTeX white paper, and rebuild Proof Blueprint
paper:
    python scripts/generate_figures.py
    cd paper && tectonic -X compile main.tex
    python scripts/build_blueprint.py

# Live-verify all scholarly citations against Crossref and arXiv APIs
citations:
    python scripts/check_citations.py

# Run full clean-clone reproduction pipeline (Lean + 10 engines + tests + paper + audit)
reproduce: lean verify test paper citations audit

# Run Build Standard v1.2.0 repository audit
audit:
    bash scripts/audit-repo.sh
