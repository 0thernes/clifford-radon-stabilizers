# Security Policy (`SECURITY.md`)

## Supported Versions

| Version | Supported |
| :--- | :--- |
| `1.1.x` | Yes |
| `1.0.x` | Security / soundness errata only |

## Scope & Threat Model

This repository is a standalone scientific formal-verification and computational research suite (Lean 4 proofs, compiled native verifiers, vendored MIT quantum simulation libraries under `third_party/`, and static documentation). It opens no network sockets, processes no personal user data, and stores no credentials. See `docs/threat-model.md` for our full integrity and supply-chain threat model (including Palomar Comparator axiom-tampering checks and SHA-256 manifest verification).

## Reporting a Vulnerability or Soundness Defect

If you discover a soundness defect in any Lean 4 theorem statement, a memory-safety issue in our C/C++/ASM verifiers, or a supply-chain integrity anomaly in `third_party/`, please email `0_0@0thernes.art` or open a GitHub issue with the appropriate finding-class label (`bug`, `error`, `hole`, `blindspot`). Reports are acknowledged within 72 hours.
