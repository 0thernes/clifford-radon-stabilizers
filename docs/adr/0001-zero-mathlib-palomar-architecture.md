# ADR 0001: Zero-Mathlib Lean 4.35.0 Core & Palomar Comparator Packaging

- **Status:** Accepted (2026-11-26)
- **Context:** Large formalizations importing Mathlib incur multi-gigabyte oleans, long CI rebuild times, version churn, and larger trusted-codebase audit surfaces when packaging for multi-kernel verification (`lake check --paranoid` / `lake comparator --paranoid`).
- **Decision:** Build the entire `CliffordRadon` formalization strictly on Lean `4.35.0` core (`Init`) with zero external Lake dependencies, `autoImplicit = false`, `module` headers, and a strict separation between statement-only `Challenge.lean`, isolated `PalomarChallenge.lean`, and zero-`sorry` `PalomarSolution.lean`, audited by `VerifyAxioms.lean` plus `NonVacuity.lean` and `AdversarialTests.lean`.
- **Consequences:** Full cold build compiles in under 45 seconds; zero external dependency supply-chain risk; every one of the 33 audited declarations depends strictly on `[propext, Classical.choice, Quot.sound]`; independent 6-kernel Palomar comparator checking runs natively in CI.
