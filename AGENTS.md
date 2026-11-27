# Agent Operating Guide (`AGENTS.md`)

Canonical instructions for AI coding and formal-verification agents operating on **Clifford–Radon Stabilizers** (`v1.0.0`).

## Repository Map

- `lean/` — Zero-Mathlib Lean `4.35.0` formalization (7 core modules, `Challenge.lean`, `PalomarChallenge.lean`, `Solution.lean`, `PalomarSolution.lean`, `comparator.json`, `CliffordRadon/NonVacuity.lean`, `CliffordRadon/AdversarialTests.lean`, `VerifyAxioms.lean`).
- `engines/` — 10-engine polyglot differential verification suite (`rust/`, `zig/`, `c11/`, `cpp23/`, `asm/`, `python/`, `quantum/`, `eshkol/`).
- `third_party/` — Pinned, unmodified MIT-licensed quantum libraries (`moonlab/`, `qgtl/`, `quantum_rng/`) with SHA-256 digests in `third_party/SHA256SUMS.json`.
- `paper/` — AMS-LaTeX manuscript (`main.tex`, `references.bib`, vector `figures/*.pdf`).
- `docs/` — WCAG 2.2 AA strict-CSP Observatory (`index.html`), interactive Proof Blueprint (`blueprint/`), ADRs (`adr/`), architecture, FAQ, glossary, threat model, operations, run log, and red-team reviews.
- `scripts/` — Figure generation, Proof Blueprint builder, live citation auditor, manifest/timestamp tooling, and Build Standard v1.2.0 audit scripts.
- `data/` — Frozen JSON verification outputs and SHA-256 data checksums.
- `dist/` — Frozen publication PDF (`clifford_radon_stabilizers.pdf`) and standalone arXiv bundle (`arxiv_submission.tar.gz`).

## Non-Negotiable Verification Invariants

1. **Zero `sorry` / Zero Custom Axioms / Zero `native_decide`:** Every declaration in `lean/VerifyAxioms.lean` must print strictly a subset of `[propext, Classical.choice, Quot.sound]`. Only `PalomarChallenge.lean` (excluded from `defaultTargets`) may contain intentional contract `sorry`s.
2. **Polyglot Differential Agreement:** Run `python engines/python/run_all_engines.py` after any algebraic or numerical change; all 10 engines must report `PASS` with zero cross-engine discrepancy.
3. **Honest Epistemic Boundaries:** Never claim bulk 2D phase Conjecture V.4 as proved (`[OPEN]`), never claim hardware quantum devices or quantum speedup, never fabricate DOIs or peer-review status.
4. **Build Standard v1.2.0 Hard Rules (R1–R8):** Push directly to `main` (no PRs, no branch protection, no commit hooks, no Dependabot/Renovate/PR-template/CodeRabbit/FUNDING).
