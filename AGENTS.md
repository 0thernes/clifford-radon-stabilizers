# Agent Operating Guide (`AGENTS.md`)

Canonical instructions for AI coding and formal-verification agents operating on **Clifford–Radon Stabilizers** (`v1.1.0`).

## Repository Map

- `lean/` — Zero-Mathlib Lean `4.35.0` formalization (7 core modules, `Challenge.lean`, `PalomarChallenge.lean`, `Solution.lean`, `PalomarSolution.lean`, `comparator.json`, `STATEMENT_FIDELITY.md`, `CliffordRadon/NonVacuity.lean`, `CliffordRadon/AdversarialTests.lean`, `VerifyAxioms.lean`, `VerifyAllDecls.lean`, `formal_model/RadonProtocol.{tla,cfg}`).
- `engines/` — 10-engine polyglot differential verification suite (`rust/`, `zig/`, `c11/` incl. symbolic CBMC + libFuzzer, `cpp23/`, `asm/`, `python/`, `quantum/`, `eshkol/`).
- `tests/` — Repository integrity, Draft 2020-12 `repo.yaml` schema, golden-value, negative, regression, and link tests (`test_repo_integrity.py`).
- `third_party/` — Pinned, unmodified MIT-licensed quantum libraries (`moonlab/`, `qgtl/`, `quantum_rng/`) with SHA-256 digests in `third_party/SHA256SUMS.json`.
- `paper/` — AMS-LaTeX manuscript (`main.tex`, `references.bib`, vector `figures/*.pdf`).
- `docs/` — WCAG 2.2 AA strict-CSP Observatory (`index.html`), interactive Proof Blueprint (`blueprint/`), ADRs (`adr/`), architecture, FAQ, glossary, threat model, operations, pre-registration, run log, and red-team reviews.
- `scripts/` — Figure generation, Proof Blueprint builder, bijective live citation auditor, 20-seed statistical study, TLA+ BFS model checker, manifest/timestamp tooling, `llms-full.txt` builder, and Build Standard v1.2.0 audit scripts.
- `data/` — Frozen JSON verification outputs (`cross_engine_verification.json`, `stats_study.json`, `citation_audit.json`, `timestamps.json`) and SHA-256 data checksums.
- `dist/` — Frozen publication PDF (`clifford_radon_stabilizers.pdf`) and standalone arXiv bundle (`arxiv_submission.tar.gz`).

## Non-Negotiable Verification Invariants

1. **Zero `sorry` / Zero Custom Axioms / Zero `native_decide`:** Both `lean/VerifyAxioms.lean` (37 named targets) and `lean/VerifyAllDecls.lean` (exhaustive `Lean.collectAxioms` sweep over every project constant) must pass strictly within `[propext, Classical.choice, Quot.sound]`. Only `PalomarChallenge.lean` (excluded from `defaultTargets`) may contain intentional contract `sorry`s.
2. **Polyglot Differential Agreement:** Run `python engines/python/run_all_engines.py` after any algebraic or numerical change; all 10 engines must report `PASS` with zero cross-engine discrepancy.
3. **Honest Epistemic Boundaries:** Never claim bulk 2D phase Conjecture V.4 as proved (`[OPEN]`), never claim hardware quantum devices or quantum speedup, never fabricate DOIs or peer-review status; maintain [`LIMITATIONS.md`](LIMITATIONS.md), [`ERRATA.md`](ERRATA.md), and [`DEVIATIONS.md`](DEVIATIONS.md).
4. **Build Standard v1.2.0 Hard Rules (R1–R8):** Push directly to `main` (no PRs, no branch protection, no commit hooks, no Dependabot/Renovate/PR-template/CodeRabbit/FUNDING).
