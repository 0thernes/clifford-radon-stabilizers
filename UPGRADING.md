# Upgrading Guide (`UPGRADING.md`)

## Upgrading from `v1.0.0` to `v1.1.0`

`v1.1.0` is strictly additive and backwards-compatible with all 20 Palomar Comparator targets of `v1.0.0`:

1. **Lean 4.35.0 Formalization (`lean/`):**
   - All original 20 declarations (`prove_t1a`–`prove_t6c`) retain identical signatures, except `AllCliffordRadonTheoremsStmt` now conjoins the 3 new Pillar-3 exactness theorems (`T3e`, `T3f`, `T3g`, bringing the Palomar suite to 23 targets).
   - Run `lake env lean VerifyAllDecls.lean` in addition to `lake env lean VerifyAxioms.lean` to audit every project constant in the Lean environment via `Lean.collectAxioms`.
2. **Polyglot Verification Suite (`engines/`):**
   - `engines/python/run_all_engines.py` now detects stale native binaries automatically via source `mtime` checks (use `--rebuild` to force full recompilation).
   - `engines/quantum/qrng_tqd_magic` now accepts `--seed <u64>` and `--shots <N>` CLI flags and reports `neg_ctrl_trials`, `neg_ctrl_detected`, `l1_vs_uniform`, and `uniform_ctrl_l1` in JSON output.
3. **Statistical Study & Integrity Suite:**
   - Run `python scripts/run_stats_study.py` to reproduce the 20-seed paired statistical study (`data/stats_study.json`).
   - Run `pytest -v engines/python/test_oracle.py tests/test_repo_integrity.py` to execute the 1,000-example derandomized Hypothesis tests and Draft 2020-12 `repo.yaml` schema / repository integrity tests.
