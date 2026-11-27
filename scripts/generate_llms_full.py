#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Generate `llms-full.txt` by concatenating canonical project documentation and Lean statements."""

from __future__ import annotations

from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SECTIONS = [
    ("README.md", "Project Overview"),
    ("CLAIMS.md", "Master Claims Ledger"),
    ("LIMITATIONS.md", "Limitations & Real-vs-Metaphor"),
    ("REPLICATION.md", "Replication Protocol"),
    ("AGENTS.md", "Agent Operating Guide"),
    ("lean/STATEMENT_FIDELITY.md", "Lean 4 Statement-Fidelity Audit"),
    ("lean/Challenge.lean", "Lean 4 Statement-Only Theorem Specifications"),
]


def main() -> int:
    chunks: list[str] = [
        "# Clifford-Radon Stabilizers — Full LLM Context (`llms-full.txt`)\n",
        f"Version: {(ROOT / 'VERSION').read_text(encoding='utf-8').strip()}\n",
    ]
    for rel, title in SECTIONS:
        p = ROOT / rel
        if p.exists():
            chunks.append(f"\n---\n\n## {title} (`{rel}`)\n\n")
            chunks.append(p.read_text(encoding="utf-8").strip() + "\n")
    out = ROOT / "llms-full.txt"
    out.write_bytes("".join(chunks).replace("\r\n", "\n").encode("utf-8"))
    print(f"Generated {out.name} ({out.stat().st_size:,} bytes)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
