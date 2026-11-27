# Contributing Guide (`CONTRIBUTING.md`)

Thank you for your interest in inspecting, reproducing, or extending **Clifford–Radon Stabilizers**!

## Standards for Mathematical & Code Contributions

1. **Zero `sorry`, Zero Custom Axioms, Zero Mathlib:** Every Lean 4 addition under `lean/CliffordRadon/` must compile with Lean `v4.35.0`, `autoImplicit = false`, zero warnings, and `VerifyAxioms.lean` printing strictly a subset of `[propext, Classical.choice, Quot.sound]`.
2. **Differential Polyglot Agreement:** Any new mathematical theorem or boundary case must be cross-verified in at least two independent engines (`engines/python/run_all_engines.py`) and backed by a falsifiable test in `engines/python/test_oracle.py`.
3. **Honest Epistemic Tagging:** Every claim must be added to `CLAIMS.md` with its exact badge (`[LEAN-6K]`, `[EXACT-COMP]`, `[NUMERICAL]`, or `[OPEN]`) and falsification condition.
4. **License Compatibility:** First-party code contributions are licensed under **Apache-2.0**; documentation and manuscript edits are licensed under **CC-BY-4.0**.

## Running Verification Locally

```bash
just reproduce
```
