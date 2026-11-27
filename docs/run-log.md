# Verification Run Log (`docs/run-log.md`)

Chronological audit trail of every full build, formal verification check, polyglot differential run, mutation test, citation check, and LaTeX compilation.

| Timestamp (UTC) | Stage | Command / Artifact | Result | Key Metrics |
| :--- | :--- | :--- | :--- | :--- |
| 2026-11-27T06:09Z | Rust 1.94 Engine | `cargo test --release && cargo clippy --all-targets -- -D warnings` | PASS | 5/5 suites, 1,000 random cases, 0 clippy warnings |
| 2026-11-27T06:09Z | C++23 Cocycle Engine | `g++ -std=c++23 -Wall -Wextra -Werror -O2 tqd_cocycle.cpp` | PASS | Type-I/II/III pentagons + levels $p+1$ vs $3$ + $L=2$ 2-gon |
| 2026-11-27T06:10Z | NASM x86-64 Assembly | `nasm -f win64 -DWIN64 walsh_radon_x64.asm` + `asm_bench_verify` | PASS | Bit-for-bit == C11 ref across $\ell = 2\dots 16$ ($65,536$ states) |
| 2026-11-27T06:13Z | ISO C11 Statevector Engine | `gcc -std=c11 -Wall -Wextra -Werror -O2 stab_verify.c -lm` | PASS | 6q ($d=64$), 6qt ($d=729$), 7q ($d=128$), SRE $\log_2(32/11)$, 100k fuzz err $= 0$ |
| 2026-11-27T06:13Z | Zig 0.17 Engine | `zig build test && zig build run` | PASS | Exact `i128` $\mathbb{Q}/\mathbb{Z}$ Radon, DFT-3, TQD |
| 2026-11-27T06:18Z | QGTL C Library | `qgtl_radon_metric.c` + `third_party/qgtl/.../differential_geometry.c` | PASS | $g$ err $\le 1.33\times 10^{-15}$, Berry $\Omega = 0$, holonomy err $1.33\times 10^{-15}$ |
| 2026-11-27T06:19Z | QRNG C Library | `qrng_tqd_magic.c` + `third_party/quantum_rng/.../quantum_rng.c` | PASS | Exact replay `0x2c22d81aad11aee0`, 7q $\chi^2_7=8.396$, $\mathbb{Z}_3$ TQD $L_1=0.009615$ |
| 2026-11-27T06:19Z | Native Eshkol v1.3.6-evolve | `python engines/eshkol/run_eshkol.py` | PASS | 6/6 LLVM JIT AD checks, err $\le 2.78\times 10^{-16}$ |
| 2026-11-27T06:24Z | Moonlab WASM v1.2.1 | `node engines/quantum/moonlab_radon_verify.mjs` | PASS | 7q Radon fid $= 1.000000000000000$, 6q $\|[g_0,g_1]\| = 2.0$, SRE exact |
| 2026-11-27T06:25Z | 10-Engine Differential Harness | `python engines/python/run_all_engines.py` | PASS | 10/10 engines 100% cross-verified (`data/cross_engine_verification.json`) |
| 2026-11-27T06:29Z | Python Oracle + Mutation Suite | `pytest -v test_oracle.py && python mutation_test.py` | PASS | 16/16 pytest + Hypothesis; **8/8 (100.0%) mutants killed** |
| 2026-11-27T13:23Z | Live Citation Audit | `python scripts/check_citations.py` | PASS | 19/19 Crossref & arXiv entries verified non-retracted |
| 2026-11-27T13:24Z | Lean 4.35.0 Full Build + Axiom Audit | `lake build && lake build CliffordRadon.NonVacuity CliffordRadon.AdversarialTests && lake env lean VerifyAxioms.lean` | PASS | 33/33 declarations strictly in `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 warnings |
| 2026-11-27T19:11Z | Lean 4.35.0 `v1.1.0` Full Build + Exhaustive Sweep | `lake build && lake env lean VerifyAxioms.lean && lake env lean VerifyAllDecls.lean && lake env leanchecker --fresh PalomarSolution` | PASS | 23 Palomar targets (`T3e`/`T3f`/`T3g`), 37/37 named + **929/929** exhaustive decls in `[propext, Classical.choice, Quot.sound]`, 0 warnings |
| 2026-11-27T19:10Z | Python `v1.1.0` Oracle, Mutation & Static Analysis | `python mutation_test.py && pytest -q test_oracle.py && ruff check ... && mypy ...` | PASS | **9/9 (100.0%)** mutants killed, 32/32 pytest (`1,000`-ex Hypothesis), 0 ruff / 0 mypy errors |
| 2026-11-27T18:10Z | 10-Engine `v1.1.0` Diff + TLA+ + 20-Seed Stats Study | `run_all_engines.py`, `check_tla_model.py`, `run_stats_study.py` | PASS | 10/10 diff (incl. $p=3$ 4-ancilla & 10k QRNG neg-ctrl), TLA+ 24/24 states + mutant, `H1/H2` $p_{\mathrm{Holm}}=3\times 10^{-4}$, `H0` $p_{\mathrm{Holm}}=0.695$ |
