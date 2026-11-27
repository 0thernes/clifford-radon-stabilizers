# Third-Party Notices & Software Provenance

This repository (`clifford-radon-stabilizers`) contains first-party code licensed under **Apache-2.0** (`LICENSE`) and first-party manuscripts, figures, and documentation licensed under **CC-BY-4.0** (`LICENSE-DOCS`).

It also bundles pinned, unmodified third-party quantum simulation and geometric libraries under `third_party/`, each retained under its original permissive **MIT License**, with exact upstream commit hashes and cryptographic SHA-256 digests recorded in `third_party/SHA256SUMS.json`:

| Component | Path | Upstream Commit | License | Role in Verification |
| :--- | :--- | :--- | :--- | :--- |
| **Moonlab** (WASM v1.2.1) | `third_party/moonlab/` | `cd3b2347e3739327548708073d7e4ac710cc6a6c` | MIT (`third_party/moonlab/LICENSE`) | Statevector quantum circuit synthesis (`H`, `CNOT`, `T`, `T†`, `S`, `S†`, `Toffoli`) verifying 7-qubit Radon synthesis fidelity (`1.0`), 6-qubit non-abelian stabilizers & commutator norm (`2.0`), and SRE $M_2$ invariance |
| **Quantum Geometric Tensor Library (QGTL)** | `third_party/qgtl/` | `770994aa8ddd858e6bb16eebb25250a7b9f67c96` | MIT (`third_party/qgtl/LICENSE`) | Native C differential geometry (`diffgeo_compute_fubini_study`, `diffgeo_compute_berry_curvature`, `diffgeo_compute_berry_phase`) verifying Theorems 6a–6b |
| **Quantum RNG (`quantum_rng`)** | `third_party/quantum_rng/` | `1a77e77f803c63883349b658361c06401cd8ceb7` | MIT (`third_party/quantum_rng/LICENSE`) | Deterministic seeded software mixer (`qrng_init`, `qrng_uint64`, `qrng_double`) driving 100,000-shot Born-rule magic-state and $\mathbb{Z}_3$ Type-I TQD sampling |

### External Toolchains (Not Vendored)

- **Lean 4** (`v4.35.0`, Apache-2.0) — zero Mathlib, zero external Lake dependencies.
- **Eshkol** (`v1.3.6-evolve` LLVM JIT automatic differentiation runtime, executed natively when `eshkol-run` is present on `PATH`, with a clean-room Python 2nd-order Taylor-jet dual-number evaluator provided in `engines/eshkol/run_eshkol.py` for environments without `eshkol-run`).
- **Rust** (`1.94.1`, MIT/Apache-2.0, zero external crates), **Zig** (`0.17.0`, MIT), **GCC/G++** (`16.1.0`), **NASM** (`2.16.03`), **Node.js**, **Python 3** (`pytest`, `hypothesis`, `matplotlib`), **Tectonic** (`0.17.0`).

No hardware quantum device, hardware entropy source, GPU acceleration, or experimental speedup is claimed anywhere in this repository.
