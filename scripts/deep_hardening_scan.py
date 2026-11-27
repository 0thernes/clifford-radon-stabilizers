#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Deep 3-Cycle Repository File/Line/Token Hardening Scanner (v1.1.0).

Walks EVERY tracked text file line-by-line checking:
  1. Zero forbidden Lean proof tokens (`sorry`, `admit`, `native_decide`, `decide +native`,
     `axiom `, `unsafe `, `partial `, `@[extern`, `implemented_by`, `maxRecDepth`,
     `maxHeartbeats`) outside `PalomarChallenge.lean` (contract) and `VerifyAllDecls.lean` (auditor).
  2. Palomar `module` headers on all `lean/**/*.lean` library/target files, zero symlinks,
     `Challenge.lean` <= 1,000 lines and <= 100 KiB, all `.lean` files <= 10,000 lines.
  3. Zero unformed LLC strings (`0thernes LLC`) anywhere in the repository.
  4. Zero raw LaTeX `$...$` strings inside strict-CSP static HTML (`docs/**/*.html`).
  5. Zero CRLF line endings in frozen manifests, data JSON, docs HTML/SVG, Lean sources, and LaTeX.
  6. Zero placeholder tokens (`TODO(fill)`, `{{PROJECT_NAME}}`, etc.) or accidental secrets.
"""

from __future__ import annotations

import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

SKIP_DIRS = {".git", ".lake", "target", ".zig-cache", "zig-out", "__pycache__", ".pytest_cache", ".hypothesis", "third_party"}
FORBIDDEN_LEAN_PATTERNS = [
    (re.compile(r"\bsorry\b"), "sorry"),
    (re.compile(r"\badmit\b"), "admit"),
    (re.compile(r"\bnative_decide\b"), "native_decide"),
    (re.compile(r"\bdecide\s*\+native\b"), "decide +native"),
    (re.compile(r"^\s*axiom\s+"), "custom axiom"),
    (re.compile(r"^\s*(?:public\s+)?unsafe\s+"), "unsafe declaration"),
    (re.compile(r"^\s*(?:public\s+)?partial\s+"), "partial declaration"),
    (re.compile(r"@\[[^\]]*extern\b"), "@[extern]"),
    (re.compile(r"@\[[^\]]*implemented_by\b"), "@[implemented_by]"),
    (re.compile(r"set_option\s+(?:maxRecDepth|maxHeartbeats)\b"), "maxRecDepth/maxHeartbeats override"),
]

SECRET_RE = re.compile(
    r"(AKIA[0-9A-Z]{16}|-----BEGIN [A-Z ]*PRIVATE KEY-----|ghp_[A-Za-z0-9]{36}|github_pat_[A-Za-z0-9_]{40,}|sk-[A-Za-z0-9_-]{32,})"
)


def strip_lean_comments(lines: list[str]) -> list[tuple[int, str]]:
    """Strip `--` line comments and nested `/- ... -/` block comments from Lean source."""
    out: list[tuple[int, str]] = []
    depth = 0
    for lineno, raw in enumerate(lines, start=1):
        i = 0
        n = len(raw)
        buf: list[str] = []
        while i < n:
            if depth == 0 and raw[i : i + 2] == "--":
                break
            if raw[i : i + 2] == "/-":
                depth += 1
                i += 2
                continue
            if depth > 0 and raw[i : i + 2] == "-/":
                depth -= 1
                i += 2
                continue
            if depth == 0:
                buf.append(raw[i])
            i += 1
        out.append((lineno, "".join(buf)))
    return out


def main() -> int:
    findings: list[str] = []
    files_scanned = 0
    lines_scanned = 0

    # 1. Lean files: forbidden tokens, symlinks, Palomar sizes, module headers
    for lp in sorted((ROOT / "lean").rglob("*.lean")):
        if ".lake" in lp.parts:
            continue
        rel = lp.relative_to(ROOT).as_posix()
        if lp.is_symlink():
            findings.append(f"[hole] Lean symlink forbidden: {rel}")
        raw_bytes = lp.read_bytes()
        if b"\r\n" in raw_bytes:
            findings.append(f"[issue] CRLF in Lean file: {rel}")
        text = raw_bytes.decode("utf-8")
        lines = text.splitlines()
        files_scanned += 1
        lines_scanned += len(lines)

        if len(lines) > 10000:
            findings.append(f"[issue] Lean file exceeds 10,000 lines: {rel} ({len(lines)})")
        if lp.name == "Challenge.lean" and (len(lines) > 1000 or len(raw_bytes) > 102400):
            findings.append(f"[issue] Challenge.lean exceeds Palomar cap (<=1000 lines, <=100KiB): {len(lines)} lines, {len(raw_bytes)} B")
        if lp.name != "VerifyAllDecls.lean" and (not lines or lines[0].strip() != "module"):
            findings.append(f"[issue] Missing Palomar `module` header on line 1: {rel}")

        if lp.name not in {"PalomarChallenge.lean", "VerifyAllDecls.lean"}:
            for lineno, code in strip_lean_comments(lines):
                for pat, label in FORBIDDEN_LEAN_PATTERNS:
                    if pat.search(code):
                        findings.append(f"[bug] Forbidden Lean token ({label}) at {rel}:{lineno}: {code.strip()}")

    # 2. All repo text files: CRLF, LLC string, placeholders, HTML raw $, secrets
    text_exts = {".md", ".tex", ".bib", ".py", ".rs", ".zig", ".c", ".cpp", ".asm", ".mjs", ".esk", ".html", ".svg", ".json", ".yaml", ".yml", ".toml", ".cff", ".txt", ".tla", ".cfg", ".sh", ".ps1"}
    lf_required_dirs = {"data", "docs", "paper", "lean"}

    for p in sorted(ROOT.rglob("*")):
        if not p.is_file():
            continue
        if any(part in SKIP_DIRS for part in p.parts):
            continue
        rel = p.relative_to(ROOT).as_posix()
        if p.suffix == ".lean":
            continue
        if p.suffix not in text_exts and p.name not in {"VERSION", "LICENSE", "LICENSE-DOCS", "justfile", "Makefile", "MANIFEST.sha256", ".env.example"}:
            continue
        raw_bytes = p.read_bytes()
        try:
            text = raw_bytes.decode("utf-8")
        except UnicodeDecodeError:
            continue
        files_scanned += 1
        lines_scanned += len(text.splitlines())

        if (p.parts[len(ROOT.parts)] in lf_required_dirs or p.name == "MANIFEST.sha256") and b"\r\n" in raw_bytes:
            findings.append(f"[issue] CRLF line endings found in {rel}")
        if "0thernes LLC" in text and rel not in {"scripts/deep_hardening_scan.py", "tests/test_repo_integrity.py"}:
            findings.append(f"[error] Unformed '0thernes LLC' reference in {rel}")
        if rel not in {"scripts/audit-repo.sh", "scripts/Audit-Repo.ps1", "scripts/deep_hardening_scan.py"}:
            if "TODO(fill)" in text or "{{PROJECT_NAME}}" in text:
                findings.append(f"[issue] Unfilled template placeholder in {rel}")
            if SECRET_RE.search(text):
                findings.append(f"[bug] Possible secret token matched in {rel}")
        if p.suffix == ".html" and re.search(r"\$[^$]+\$", text):
            findings.append(f"[issue] Raw LaTeX $...$ found in strict-CSP HTML: {rel}")

    if findings:
        print(f"Deep Hardening Scan FAILED ({len(findings)} findings across {files_scanned} files / {lines_scanned} lines):")
        for f in findings:
            print(f"  - {f}")
        return 1

    print(f"Deep Hardening Scan PASS: 0 findings across {files_scanned} files ({lines_scanned:,} lines).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
