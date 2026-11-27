# Repository Hardening Index & Table of Contents (`HARDENING_INDEX.md`)

Complete folder-by-folder and file-by-file inventory of **Clifford–Radon Stabilizers (`v1.1.0`)**, recording the role and verification gate for every tracked source, formalization, engine, manuscript, test, and governance artifact audited across all three hardening cycles.

## Table of Contents

1. [Root Governance, Manifests & Metadata](#1-root-governance-manifests--metadata)
2. [Zero-Mathlib Lean 4.35.0 Formalization (`lean/`)](#2-zero-mathlib-lean-4350-formalization-lean)
3. [10-Engine Polyglot Verification Suite (`engines/`)](#3-10-engine-polyglot-verification-suite-engines)
4. [AMS-LaTeX Manuscript & Vector Figures (`paper/`, `dist/`)](#4-ams-latex-manuscript--vector-figures-paper-dist)
5. [Automation, Audit & Integrity Scripts (`scripts/`, `tests/`, `examples/`)](#5-automation-audit--integrity-scripts-scripts-tests-examples)
6. [Documentation, Observatory, Blueprint & ADRs (`docs/`)](#6-documentation-observatory-blueprint--adrs-docs)
7. [Frozen Evidence & Vendored Third-Party Libraries (`data/`, `third_party/`)](#7-frozen-evidence--vendored-third-party-libraries-data-third_party)
8. [CI/CD & GitHub Configuration (`.github/`, `.cursor/`)](#8-cicd--github-configuration-github-cursor)

---

## 1. Root Governance, Manifests & Metadata

| File | Role | Primary Audit Gate |
| :--- | :--- | :--- |
| `README.md` | Project overview, live CI/Pages badges, quickstart, 10-engine matrix, verbatim 37-line `#print axioms` | `check_readme_axioms.py`, `test_repo_integrity.py` |
| `VERSION` | Canonical SemVer release pin (`1.1.0`) | `test_repo_integrity.py` (`A08`) |
| `CHANGELOG.md` | Keep-a-Changelog release history (`v1.0.0`, `v1.1.0`) | `audit-repo.sh` (`A11`) |
| `CLAIMS.md` | Master claims ledger with `[LEAN-6K]` / `[EXACT-COMP]` / `[NUMERICAL]` / `[OPEN]` badges and falsification criteria | Playbook v1.3 #1, #14 |
| `LIMITATIONS.md` | Explicit scope boundaries, `[OPEN]` Conjecture V.4, classical simulation boundary | Playbook v1.3 #14, Build Standard `B01` |
| `ERRATA.md` | Versioned errata & post-release corrections ledger (`v1.0.0` → `v1.1.0` findings) | Playbook v1.3 #28 |
| `DEVIATIONS.md` | Explicit Build Standard v1.2.0 deviations (`B24: n/a`, `B44: partial`) | Build Standard `R5` |
| `REPLICATION.md` | Clean-clone reproduction protocol & verification run history | Build Standard `A10`, `B44` |
| `HARDENING_LOG.md` | 3-cycle hardening findings log using R7 10-class taxonomy | Build Standard `R7`, Playbook 10-pass |
| `HARDENING_INDEX.md` | This complete folder/file Table of Contents | Cycle 3 full-repo index |
| `UPGRADING.md` | SemVer upgrade guide (`v1.0.0` → `v1.1.0`) | Build Standard `A36` |
| `ROADMAP.md` | Research & engineering roadmap (incl. `[OPEN]` bulk 2D Conjecture V.4) | Build Standard `A37` |
| `CONTRIBUTING.md`, `CODE_OF_CONDUCT.md`, `SECURITY.md`, `SUPPORT.md` | Community, security reporting, and maintainer policies | Build Standard `A12`–`A15` |
| `LICENSE`, `LICENSE-DOCS`, `THIRD_PARTY_NOTICES.md` | Apache-2.0 (code), CC-BY-4.0 (paper/docs), MIT (vendored third-party) | Build Standard `A09`, `A26` |
| `CITATION.cff`, `codemeta.json` | Machine-readable scholarly citation & software metadata (`1.1.0`, ORCID) | Build Standard `A16` |
| `repo.yaml`, `repo-standard.schema.json` | Build Standard v1.2.0 Draft 2020-12 compliance manifest & schema | `test_repo_integrity.py` |
| `formalization.yaml` | Palomar / formalization contract metadata (`v1.1.0`, 23 targets) | Playbook v1.3 #3 |
| `pyproject.toml`, `requirements.txt`, `rust-toolchain.toml`, `justfile` | Python/Rust packaging, tooling config (`ruff`, `mypy`, `pytest`), reproducible task runner | `ruff`, `mypy`, `pytest` |
| `AGENTS.md`, `CLAUDE.md`, `GEMINI.md`, `llms.txt`, `llms-full.txt` | Agent instructions & LLM context bundles | `audit-repo.sh` (`A31`–`A33`) |
| `MANIFEST.sha256`, `MANIFEST.sha256.tsr`, `MANIFEST.sha256.ots` | LF-normalized SHA-256 manifest + OpenSSL-verified DigiCert RFC 3161 + 3-calendar OTS proofs | `generate_manifests.py --verify-only`, `stamp_timestamps.py --verify` |
| `.editorconfig`, `.gitattributes`, `.gitignore`, `.env.example` | LF line endings, ignore patterns, zero-secret env template | `deep_hardening_scan.py` |

## 2. Zero-Mathlib Lean 4.35.0 Formalization (`lean/`)

| File | Role | Audit Gate |
| :--- | :--- | :--- |
| `lean/lean-toolchain`, `lean/lakefile.toml`, `lean/lake-manifest.json` | Pinned `leanprover/lean4:v4.35.0`, zero Mathlib, `autoImplicit = false`, `PalomarChallenge` excluded from `defaultTargets` | `lake build`, `deep_hardening_scan.py` |
| `lean/CliffordRadon/Basic.lean` | `QPhase` ($\mathbb{Q}/\mathbb{Z}$), `Vec p ℓ`, recursive `InDiagClifford`, `PhaseRing`, `OnSiteStabOp`, `MomentRing` | `lake build` |
| `lean/CliffordRadon/OrbitDrop.lean` | Theorems 1a–1c ($p$-scaling, orbit-sum, hyperplane Radon level drops) | `lake build` |
| `lean/CliffordRadon/NewtonLift.lean` | Theorem 1d (Newton–binomial basis + constructive CGK lift) | `lake build` |
| `lean/CliffordRadon/RadonUniversality.lean` | Theorems 2a–2c (finite-field Radon inversion + complete resolution of Conjecture B.5 Eqs. 118–119) | `lake build` |
| `lean/CliffordRadon/AncillaSeparation.lean` | Theorems 3a–3g (qubit Walsh–Hadamard parity, universal 6-qudit non-abelian $\mathrm{CCZ}_p$, $\mathrm{DFT}_3$ collapse, mod-3 obstruction, universal 4-ancilla upper bound incl. $p=3$ $\mathbb{Z}/9\mathbb{Z}$ cubic, universal 2-ancilla impossibility, affine-shift obstruction) | `lake build` |
| `lean/CliffordRadon/TQDObstruction.lean` | Theorems 4 & 5a–5d (canonical Type-I TQD exact level $p+1$, exponent-$p$ collapse, on-site phase stripping, Else–Nayak vanishing for $k \le p-1$, sharp carry SPT saturation at $k=p$) | `lake build` |
| `lean/CliffordRadon/QuantumGeometry.lean` | Theorems 6a–6c (exact QGT–covariance law, zero Berry curvature, PSD metric, exact Weyl–Heisenberg $2\alpha$-moment / SRE lift invariance) | `lake build` |
| `lean/CliffordRadon.lean` | Umbrella module export | `lake build` |
| `lean/Challenge.lean`, `lean/PalomarChallenge.lean`, `lean/Solution.lean`, `lean/PalomarSolution.lean`, `lean/comparator.json` | 23-target Palomar Comparator contract (`T1a`–`T6c` + `ALL`) | `lake check --paranoid`, `lake comparator --paranoid`, `leanchecker` |
| `lean/CliffordRadon/NonVacuity.lean` | `faithfulPhaseRing` (`one ≠ zero`), `faithfulMomentRing` ($\mathbb{Z}[\mathbb{Q}/\mathbb{Z}]$ with `F(chi 0)=1 ∧ chi(1/2)≠chi 0`), `ccz2_strict_level3`, 6 nontrivial pillar witnesses | `lake build`, `VerifyAxioms.lean` |
| `lean/CliffordRadon/AdversarialTests.lean` | 8 concrete negative boundary refutations | `lake build`, `VerifyAxioms.lean` |
| `lean/VerifyAxioms.lean`, `lean/VerifyAllDecls.lean` | 37-declaration `#print axioms` audit + exhaustive metaprogrammatic `Lean.collectAxioms` sweep across every declaration | `VerifyAxioms.lean`, `VerifyAllDecls.lean`, `check_readme_axioms.py` |
| `lean/STATEMENT_FIDELITY.md` | 1-to-1 statement-fidelity audit mapping every theorem in `paper/main.tex` to `Challenge.lean` | Playbook v1.3 #3 |
| `lean/formal_model/RadonProtocol.tla`, `RadonProtocol.cfg` | Finite-state TLA+ specification of 7-qubit Radon $\mathrm{CCZ}_2$ encoding protocol (`TypeOK`, `ParityInvariant`, `Safety`) | `scripts/check_tla_model.py` |

## 3. 10-Engine Polyglot Verification Suite (`engines/`)

| File | Role | Audit Gate |
| :--- | :--- | :--- |
| `engines/rust/src/{lib.rs,main.rs}`, `Cargo.{toml,lock}` | `#![forbid(unsafe_code)]` exact `i128` verifier (T1–T5 + `p=2` & `p=3` 4-ancilla + exhaustive $p \le 11$ + 1,000 random property cases) | `cargo test --release`, `cargo clippy -- -D warnings` |
| `engines/zig/src/{root.zig,main.zig}`, `build.zig`, `build.zig.zon` | Zig 0.17 exact `i128` $\mathbb{Q}/\mathbb{Z}$ verifier | `zig build test`, `zig build run` |
| `engines/c11/stab_verify.c`, `fuzz_radon.c`, `Makefile` | ISO C11 statevector verifier (6q/6qt/7q, SRE $\log_2(32/11)$, 100k fuzz) + symbolic CBMC & libFuzzer target (`fuzz_radon.c`) | GCC `-Werror` + ASan/UBSan + CBMC |
| `engines/cpp23/tqd_cocycle.cpp` | C++23 exhaustive $H^3(\mathbb{Z}_p^3, U(1))$ Type-I/II/III 3-cocycle pentagons & carry SPT ($L=2,3$) | G++ `-Werror` + ASan/UBSan |
| `engines/asm/{walsh_radon_x64.asm,walsh_radon_fallback.c,asm_bench_verify.c}` | x86-64 NASM Assembly FWHT (Win64 + ELF64 with `.note.GNU-stack`) differential vs ISO C11 ($\ell = 2\dots 16$) | NASM + GCC ASan/UBSan |
| `engines/python/{clifford_radon_oracle.py,test_oracle.py,mutation_test.py,run_all_engines.py}` | Exact `Fraction` oracle, 32-test `pytest` + 1,000-example `Hypothesis`, 9/9 (100%) mutation tester, staleness-aware 10-engine differential harness | `pytest`, `mutation_test.py`, `ruff`, `mypy` |
| `engines/quantum/{moonlab_radon_verify.mjs,qgtl_radon_metric.c,qrng_tqd_magic.c}` | Moonlab WASM v1.2.1 circuit verifier, QGTL differential geometry, QRNG 128-state codeword sampler + 10k negative control + seeded stats arms | Node 22+, GCC ASan/UBSan, `run_stats_study.py` |
| `engines/eshkol/{radon_qgt_ad.esk,sre_magic_ad.esk,tqd_cocycle_ad.esk,run_eshkol.py}` | Native Eshkol v1.3.6-evolve LLVM AD + exact Python 2nd-order Taylor-jet fallback | `run_eshkol.py --json` |

## 4. AMS-LaTeX Manuscript & Vector Figures (`paper/`, `dist/`)

| File | Role | Audit Gate |
| :--- | :--- | :--- |
| `paper/main.tex`, `paper/references.bib` | Complete AMS-LaTeX white paper (`v1.1.0`) & 19-entry BibTeX database | Tectonic 0 warnings / 0.00pt hboxes, `check_citations.py` |
| `paper/figures/fig{1..4}_*.pdf` | 4 publication vector PDF figures regenerated directly from `data/*.json` | `generate_figures.py` |
| `dist/clifford_radon_stabilizers.pdf`, `dist/arxiv_submission.tar.gz` | Frozen manuscript PDF & clean-room deterministic arXiv source bundle | `MANIFEST.sha256`, clean-room Tectonic CI |

## 5. Automation, Audit & Integrity Scripts (`scripts/`, `tests/`, `examples/`)

| File | Role | Audit Gate |
| :--- | :--- | :--- |
| `scripts/check_readme_axioms.py` | Audits 37 declarations strictly in `[propext, Classical.choice, Quot.sound]` + verbatim `README.md` parity + tamper test | CI `lean4-6kernel` |
| `scripts/check_citations.py` | Bijective `\cite{}` ↔ `.bib` parity + live Crossref/arXiv title, author & retraction check | `data/citation_audit.json` |
| `scripts/check_tla_model.py` | Exhaustive 24-state BFS checker for `RadonProtocol.tla` + negative sign-mutant rejection | CI `polyglot-linux-sanitizers` |
| `scripts/run_stats_study.py` | Pre-registered 20-seed × 20,000-shot Holm–Bonferroni + bootstrap CI + permutation study on compiled `qrng_tqd_magic` | `data/stats_study.json` |
| `scripts/generate_figures.py`, `scripts/build_blueprint.py`, `scripts/generate_llms_full.py` | Figures + `social-preview.png`, 23-target Proof Blueprint & WCAG 2.2 AA Observatory, `llms-full.txt` | `ruff`, `mypy`, `deep_hardening_scan.py` |
| `scripts/generate_manifests.py`, `scripts/stamp_timestamps.py` | LF-normalized SHA-256 manifests + OpenSSL-verified RFC 3161 & 3-calendar OTS anchoring/verification | CI `paper-manifest-provenance` |
| `scripts/deep_hardening_scan.py`, `scripts/Audit-Repo.ps1`, `scripts/audit-repo.sh`, `scripts/audit-checks.tsv` | Token/axiom/Palomar/CRLF/HTML scanner + Build Standard v1.2.0 90-item auditors | CI `paper-manifest-provenance` |
| `tests/test_repo_integrity.py` | Draft 2020-12 `repo.yaml` validation, SemVer consistency, zero LLC, relative links, golden & regression tests | `pytest` |
| `examples/quickstart_radon.py` | Minimal runnable example demonstrating Conjecture B.5, DFT-3 collapse, and Type-I TQD | CI `polyglot-linux-sanitizers` |

## 6. Documentation, Observatory, Blueprint & ADRs (`docs/`)

| File | Role | Audit Gate |
| :--- | :--- | :--- |
| `docs/index.html`, `docs/blueprint/{index.html,dependency_graph.svg}`, `docs/.nojekyll` | WCAG 2.2 AA strict-CSP Observatory & 23-target searchable Lean Proof Blueprint | `deep_hardening_scan.py`, Pages deploy |
| `docs/media/social-preview.{svg,png}` | Repository social preview artwork (SVG + 1280×640 PNG) | `generate_figures.py` |
| `docs/adr/{README.md,0001-zero-mathlib-palomar-architecture.md,0002-polyglot-differential-verification.md}` | Architecture Decision Records | Build Standard `A27` |
| `docs/{architecture.md,faq.md,glossary.md,operations.md,preregistration.md,run-log.md,threat-model.md}` | Architecture, FAQ, glossary, ops runbook, pre-registered stats plan, run log, threat model | Build Standard `A22`–`A30`, `B04` |
| `docs/reviews/red-team-audit.md` | Adversarial red-team findings ledger (`RT-01`–`RT-16`) | Build Standard `R7`, Playbook v1.3 |

## 7. Frozen Evidence & Vendored Third-Party Libraries (`data/`, `third_party/`)

| File | Role | Audit Gate |
| :--- | :--- | :--- |
| `data/{cross_engine_verification,stats_study,citation_audit,moonlab_verification,qgtl_verification,qrng_verification,eshkol_verification,timestamps}.json`, `data/MANIFEST.sha256` | Frozen deterministic verification evidence & checksums | `sha256sum -c data/MANIFEST.sha256` |
| `third_party/{moonlab,qgtl,quantum_rng}/`, `third_party/{README.md,SHA256SUMS.json,.gitattributes}` | Vendored MIT quantum libraries with pinned commit provenance & SHA-256 manifest | `generate_manifests.py --verify-only` |

## 8. CI/CD & GitHub Configuration (`.github/`, `.cursor/`)

| File | Role | Audit Gate |
| :--- | :--- | :--- |
| `.github/workflows/{ci.yml,pages.yml}` | Informational 6-kernel Lean + negative tamper + `VerifyAllDecls` + 10-engine + ASan/UBSan + CBMC + TLA+ + stats + 3-OS + clean-room Tectonic + SLSA provenance + Pages deploy | Live GitHub Actions GREEN |
| `.github/ISSUE_TEMPLATE/{bug_report.yml,research_finding.yml,config.yml}`, `.github/labels.yml` | Issue forms & taxonomy (zero PR templates / zero Dependabot / zero FUNDING per Build Standard `R1`–`R4`) | `test_repo_integrity.py` (`R4`) |
| `.cursor/rules/project.mdc` | Editor/agent workspace guidance | Build Standard `A31` |
