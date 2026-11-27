# Frequently Asked Questions (`docs/faq.md`)

**Q1: Does this paper prove Conjecture V.4 (Conjecture I.2) of Fechisin et al. (`arXiv:2610.00464v1`) in full 2D bulk generality?**
No — we are 100% explicit about that boundary! We completely prove **Conjecture B.5 (Eqs. 118–119)** universally (`[LEAN-6K]`), prove the exact ancilla complexity and modulo-3 phase transition of $\mathrm{CCZ}_p$ (`[LEAN-6K]`), prove that the canonical Type-I TQD tetrahedron phase has **exact Clifford level $p + 1$** (`[LEAN-6K]`), and prove the complete **1D Else–Nayak Type-I/II boundary-anomaly vanishing for $k \le p - 1$ and sharp carry saturation at $k = p$** (`[LEAN-6K]`). Extending this boundary obstruction to arbitrary 2D finite-depth local unitaries acting on alternative bulk lattice Hamiltonians remains explicitly marked `[OPEN]`.

**Q2: Why does `PalomarChallenge.lean` contain `sorry`?**
In the Palomar Comparator protocol (`comparator.json`), `PalomarChallenge.lean` is the statement-only signature contract (`sorry` placeholders) against which the comparator verifies our zero-`sorry` `PalomarSolution.lean`. It is excluded from `defaultTargets` in `lakefile.toml`, and zero production or audited modules import it.

**Q3: Do I need Eshkol installed to run the test suite?**
No. When native `eshkol-run` (tested with Eshkol Compiler `v1.3.6-evolve`) is present on `PATH`, `engines/eshkol/run_eshkol.py` executes all three `.esk` files directly on Eshkol's LLVM JIT automatic differentiation engine. On machines without `eshkol-run` (such as vanilla Linux CI runners), it cleanly runs an exact Python 2nd-order Taylor-jet dual-number evaluator and transparently logs `"backend": "python-dual-number-fallback"`.

**Q4: Are any hardware quantum processors or hardware QRNG devices claimed?**
No. Moonlab WASM, QGTL, and `quantum_rng` execute deterministic classical CPU simulations.
