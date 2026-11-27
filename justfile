# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue

set shell := ["bash", "-euo", "pipefail", "-c"]
set windows-shell := ["powershell.exe", "-NoProfile", "-Command"]

# Show available recipes
default:
    @just --list

# Build Lean 4.35.0 proofs, 37 named axiom prints, exhaustive VerifyAllDecls sweep & leanchecker
lean:
    cd lean && lake build && lake build PalomarChallenge CliffordRadon.NonVacuity CliffordRadon.AdversarialTests && lake env lean VerifyAxioms.lean && lake env lean VerifyAllDecls.lean && lake env leanchecker --fresh PalomarSolution

# Run all 10 polyglot verification engines and cross-check differential agreement
verify:
    python engines/python/run_all_engines.py

# Run 20-seed pre-registered statistical study and TLA+ exhaustive BFS model check
stats:
    python scripts/run_stats_study.py
    python scripts/check_tla_model.py

# Run pytest (1,000 derandomized Hypothesis cases + repo integrity), mutation testing, Rust, Zig, ruff, mypy
test:
    pytest -v engines/python/test_oracle.py tests/test_repo_integrity.py
    cd engines/python && python mutation_test.py
    cd engines/rust && cargo test --release && cargo clippy --all-targets -- -D warnings
    cd engines/zig && zig build test
    ruff check engines/python scripts examples tests
    mypy engines/python scripts examples tests

# Regenerate vector PDF figures, social preview PNG, AMS-LaTeX white paper, Proof Blueprint & llms-full.txt
paper:
    python scripts/generate_figures.py
    cd paper && tectonic -X compile main.tex
    python scripts/build_blueprint.py
    python scripts/generate_llms_full.py

# Live-verify all scholarly citations (with bijective cite<->bib parity) against Crossref and arXiv APIs
citations:
    python scripts/check_citations.py

# Run full clean-clone reproduction pipeline (Lean + 10 engines + stats/TLA+ + tests + paper + citations + audit)
reproduce: lean verify stats test paper citations audit

# Run Build Standard v1.2.0 repository audit and deep token hardening scan
audit:
    python scripts/deep_hardening_scan.py
    bash scripts/audit-repo.sh
