# Operations, Preservation & Backup Strategy (`docs/operations.md`)

## Artifact Archival & Offsite Mirrors

1. **Primary Remote:** Public GitHub repository `https://github.com/0thernes/clifford-radon-stabilizers` (default branch `main`).
2. **Master Research Archive Mirror:** Registered as a pinned git submodule + frozen PDF + SHA-256 digest in `https://github.com/0thernes/0thernes-research-archive` (`registry/PAPERS.json`, `RESULTS.md`, `EVIDENCE.md`).
3. **Offline Git Bundle Backup:** Local backup bundles can be exported at any release tag via:
   ```bash
   git bundle create clifford-radon-stabilizers-v1.0.0.bundle --all
   ```
4. **Long-Term Preservation & Cryptographic Timestamps:**
   - LF-normalized `MANIFEST.sha256` and `data/MANIFEST.sha256` cover all source, proof, figure, data, and release artifacts.
   - RFC 3161 DigiCert timestamp (`.tsr`) and OpenTimestamps Bitcoin-anchored proof (`.ots`) anchor `MANIFEST.sha256` immutably.
   - Software Heritage archival snapshot requested via Save Code Now upon public release (with any proof-of-work / CAPTCHA status transparently logged).

## Zero Runtime State / Zero Migrations

This repository is a purely deterministic formal-proof and offline computation project with no databases, background daemons, or user-data storage requiring runtime migrations.
