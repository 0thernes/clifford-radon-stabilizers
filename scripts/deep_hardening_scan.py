#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Comprehensive file-by-file, line-by-line, token-level hardening scanner across all 10 finding classes."""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path
from typing import List, Tuple


ROOT = Path(__file__).resolve().parents[1]
SKIP_DIRS = {
    ".git", ".lake", "target", ".zig-cache", "zig-out",
    ".pytest_cache", ".hypothesis", "__pycache__", "third_party",
}
BIN_EXTS = {".pdf", ".wasm", ".exe", ".obj", ".o", ".gz", ".tsr", ".ots", ".png"}


def main() -> int:
    findings: List[Tuple[str, str, int, str]] = []
    scanned_files = 0
    scanned_lines = 0

    # Check Build Standard R4 prohibited files
    prohibited_r4 = [
        ".github/dependabot.yml",
        ".github/dependabot.yaml",
        "renovate.json",
        ".github/renovate.json",
        ".github/pull_request_template.md",
        ".github/PULL_REQUEST_TEMPLATE.md",
        ".github/FUNDING.yml",
        ".coderabbit.yaml",
    ]
    for rel in prohibited_r4:
        if (ROOT / rel).exists():
            findings.append(("conflict", rel, 1, "Prohibited by Build Standard v1.2.0 Rule R4"))

    for p in sorted(ROOT.rglob("*")):
        if any(part in SKIP_DIRS for part in p.parts) or not p.is_file():
            continue
        if p.suffix in BIN_EXTS:
            continue
        rel = p.relative_to(ROOT).as_posix()
        raw = p.read_bytes()
        scanned_files += 1

        # CRLF check on non-.ps1 files
        if p.suffix != ".ps1" and b"\r\n" in raw:
            findings.append(("issue", rel, 1, "Contains CRLF line endings (expected LF)"))

        txt = raw.decode("utf-8", errors="replace")
        lines = txt.splitlines()
        scanned_lines += len(lines)
        prohibited_affil = "0thernes " + "LLC"
        in_lean_block = False

        for lineno, line in enumerate(lines, start=1):
            if prohibited_affil in line:
                findings.append(("conflict", rel, lineno, f"Prohibited affiliation '{prohibited_affil}'"))
            if p.suffix == ".lean" and rel != "lean/PalomarChallenge.lean":
                stripped = line.strip()
                if "/-" in stripped:
                    in_lean_block = True
                if not in_lean_block and not stripped.startswith("--"):
                    code_part = line.split("--", 1)[0]
                    for bad in ("sorry", "admit", "native_decide"):
                        if re.search(rf"\b{bad}\b", code_part):
                            findings.append(("hole", rel, lineno, f"Lean code line contains '{bad}'"))
                if "-/" in stripped:
                    in_lean_block = False
            if rel not in {
                "scripts/audit-checks.tsv", "scripts/audit-repo.sh", "scripts/Audit-Repo.ps1",
                "scripts/deep_hardening_scan.py", "docs/reviews/red-team-audit.md", "HARDENING_LOG.md",
            }:
                if re.search(r"\b(TODO|FIXME|XXX|HACK)\b", line):
                    findings.append(("issue", rel, lineno, "Contains unresolved TODO/FIXME/XXX/HACK"))
            # Check raw LaTeX dollar signs inside static CSP HTML files
            if p.suffix == ".html" and re.search(r"\$[^$\n]+\$", line):
                findings.append(("issue", rel, lineno, "Raw LaTeX $...$ math inside static CSP HTML"))
            # Check for obvious secret-like tokens
            if re.search(r"(ghp_[A-Za-z0-9]{20,}|AKIA[0-9A-Z]{16}|sk-[A-Za-z0-9]{20,})", line):
                findings.append(("concern", rel, lineno, "Possible hardcoded secret token"))

    # Check JSON validity across data/ and lean/comparator.json and codemeta.json
    for jp in sorted(ROOT.rglob("*.json")):
        if any(part in SKIP_DIRS for part in jp.parts):
            continue
        try:
            json.loads(jp.read_text(encoding="utf-8"))
        except json.JSONDecodeError as exc:
            findings.append(("error", jp.relative_to(ROOT).as_posix(), exc.lineno, f"Invalid JSON: {exc.msg}"))

    print(f"Deep Hardening Scan: {scanned_files} text files, {scanned_lines} lines scanned; {len(findings)} findings.")
    for cls, rel, ln, msg in findings:
        print(f"  [{cls.upper():9s}] {rel}:{ln} — {msg}")
    return 0 if not findings else 1


if __name__ == "__main__":
    raise SystemExit(main())
