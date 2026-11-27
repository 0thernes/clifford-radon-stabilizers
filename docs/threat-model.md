# Threat Model & Verification Integrity (`docs/threat-model.md`)

## Assets Protected

1. **Soundness of Lean 4 Formal Proofs (`lean/`):** Guaranteeing zero `sorry`, zero custom axioms, zero `native_decide`, zero statement-rewriting tampering, and non-vacuous interfaces.
2. **Integrity of Vendored Third-Party Libraries (`third_party/`):** Pinning exact MIT upstream commits (`Moonlab`, `QGTL`, `quantum_rng`) with cryptographic SHA-256 checksums (`third_party/SHA256SUMS.json`).
3. **Memory Safety of Native Engines (`engines/{c11,cpp23,asm,quantum}`):** Compiling with `-Wall -Wextra -Werror` and verifying with AddressSanitizer + UndefinedBehaviorSanitizer (`-fsanitize=address,undefined`) in CI, alongside `#![forbid(unsafe_code)]` in Rust.
4. **Bibliographic & Claim Integrity:** Preventing fabricated citations, retracted references, or overstated open-problem claims.

## Mitigations & Controls

| Threat Vector | Mitigation Implemented |
| :--- | :--- |
| Hidden `sorry`, `admit`, `axiom`, or `native_decide` in Lean proofs | `VerifyAxioms.lean` audits all 33 targets strictly within `[propext, Classical.choice, Quot.sound]`; Palomar Comparator negative tamper test in CI deliberately injects a forbidden axiom and verifies rejection. |
| Vacuous abstract hypotheses (`PhaseRing` / `MomentRing` uninhabited) | `CliffordRadon/NonVacuity.lean` explicitly constructs `faithfulPhaseRing` (`one ≠ zero`) and `intMomentRing` (`F 1 = 1`) and instantiates all 6 pillars. |
| Specification drift between Lean math and physical Hilbert spaces | 10-engine polyglot differential harness (`engines/python/run_all_engines.py`) cross-checks Lean against Rust, Zig, ISO C11 statevectors, C++23, NASM x64, Python exact `Fraction` oracle (8/8 mutation kill rate), Moonlab WASM, QGTL, QRNG, and native Eshkol LLVM AD. |
| Memory corruption / UB in C, C++, or x86-64 NASM | GCC `-Wall -Wextra -Werror`, ASan + UBSan in CI, 100,000-case deterministic fuzzer, and bit-for-bit comparison of NASM x64 against portable ISO C11 fallback. |
| Silent tampering of frozen PDFs or data files | LF-normalized `MANIFEST.sha256`, `data/MANIFEST.sha256`, RFC 3161 DigiCert `.tsr`, OpenTimestamps `.ots`, and GitHub SLSA `attest-build-provenance` in release CI. |
| Supply-chain secret leakage | Zero secrets, tokens, or network credentials exist in code; `.env.example` documents optional tool paths only; CI runs report-only secret & audit scans. |
