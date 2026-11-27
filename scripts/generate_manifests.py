#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Package frozen PDF, standalone clean-room arXiv tarball, social preview SVG,
verify third_party/SHA256SUMS.json, and write LF-normalized MANIFEST.sha256 + data/MANIFEST.sha256.
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import shutil
import tarfile
from pathlib import Path
from typing import List


ROOT = Path(__file__).resolve().parents[1]
DIST_DIR = ROOT / "dist"
PAPER_DIR = ROOT / "paper"
DATA_DIR = ROOT / "data"
MEDIA_DIR = ROOT / "docs" / "media"


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def verify_third_party_checksums() -> None:
    sums_path = ROOT / "third_party" / "SHA256SUMS.json"
    data = json.loads(sums_path.read_text(encoding="utf-8"))
    entries = data.get("files", data) if isinstance(data, dict) else data
    checked = 0
    if isinstance(entries, dict):
        for rel, expected in entries.items():
            if not isinstance(expected, str) or len(expected) != 64:
                continue
            p = ROOT / "third_party" / rel
            if not p.exists():
                p = ROOT / rel
            if p.exists():
                got = sha256_file(p)
                if got.lower() != expected.lower():
                    raise AssertionError(f"third_party SHA-256 mismatch for {rel}: {got} != {expected}")
                checked += 1
    print(f"Verified third_party/SHA256SUMS.json ({checked} pinned files intact)")


def write_social_preview() -> None:
    MEDIA_DIR.mkdir(parents=True, exist_ok=True)
    svg = """<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1280 640" role="img" aria-label="Clifford-Radon Stabilizers Social Preview">
  <defs>
    <linearGradient id="bg" x1="0" y1="0" x2="1" y2="1">
      <stop offset="0%" stop-color="#0b1220"/>
      <stop offset="100%" stop-color="#172554"/>
    </linearGradient>
  </defs>
  <rect width="1280" height="640" fill="url(#bg)"/>
  <rect x="44" y="44" width="1192" height="552" rx="18" fill="none" stroke="#3b82f6" stroke-opacity="0.35" stroke-width="2"/>
  <text x="84" y="116" fill="#93c5fd" font-family="system-ui,Segoe UI,sans-serif" font-size="22" font-weight="700" letter-spacing="2">LEAN 4.35.0 (0 MATHLIB, 0 SORRY) · 10 POLYGLOT ENGINES · ARXIV:2610.00464v1</text>
  <text x="84" y="198" fill="#ffffff" font-family="system-ui,Segoe UI,sans-serif" font-size="52" font-weight="800">Clifford–Radon Stabilizers</text>
  <text x="84" y="256" fill="#cbd5e1" font-family="system-ui,Segoe UI,sans-serif" font-size="27">Finite-Field Radon Universality, Modulo-3 Ancilla Phase Transitions,</text>
  <text x="84" y="294" fill="#cbd5e1" font-family="system-ui,Segoe UI,sans-serif" font-size="27">Canonical Type-I TQD Obstructions &amp; Quantum Geometry</text>
  <g transform="translate(84, 350)">
    <rect width="262" height="126" rx="12" fill="#0f172a" stroke="#22c55e" stroke-width="2"/>
    <text x="20" y="48" fill="#4ade80" font-family="system-ui,sans-serif" font-size="34" font-weight="800">33 / 33</text>
    <text x="20" y="82" fill="#e2e8f0" font-family="system-ui,sans-serif" font-size="17">Lean 4 Palomar Targets</text>
    <text x="20" y="106" fill="#94a3b8" font-family="system-ui,sans-serif" font-size="14">3 standard axioms only</text>
  </g>
  <g transform="translate(366, 350)">
    <rect width="262" height="126" rx="12" fill="#0f172a" stroke="#38bdf8" stroke-width="2"/>
    <text x="20" y="48" fill="#38bdf8" font-family="system-ui,sans-serif" font-size="34" font-weight="800">10 / 10</text>
    <text x="20" y="82" fill="#e2e8f0" font-family="system-ui,sans-serif" font-size="17">Polyglot Engines PASS</text>
    <text x="20" y="106" fill="#94a3b8" font-family="system-ui,sans-serif" font-size="14">Rust Zig C11 C++23 ASM Py</text>
  </g>
  <g transform="translate(648, 350)">
    <rect width="262" height="126" rx="12" fill="#0f172a" stroke="#f472b6" stroke-width="2"/>
    <text x="20" y="48" fill="#f472b6" font-family="system-ui,sans-serif" font-size="34" font-weight="800">p mod 3</text>
    <text x="20" y="82" fill="#e2e8f0" font-family="system-ui,sans-serif" font-size="17">CCZ Ancilla Transition</text>
    <text x="20" y="106" fill="#94a3b8" font-family="system-ui,sans-serif" font-size="14">r_ab=3 (p≡1) vs ≥4 (p≢1)</text>
  </g>
  <g transform="translate(930, 350)">
    <rect width="266" height="126" rx="12" fill="#0f172a" stroke="#fbbf24" stroke-width="2"/>
    <text x="20" y="48" fill="#fbbf24" font-family="system-ui,sans-serif" font-size="34" font-weight="800">100%</text>
    <text x="20" y="82" fill="#e2e8f0" font-family="system-ui,sans-serif" font-size="17">Moonlab QGTL QRNG Eshkol</text>
    <text x="20" y="106" fill="#94a3b8" font-family="system-ui,sans-serif" font-size="14">8/8 mutation kill · 19/19 DOIs</text>
  </g>
  <text x="84" y="548" fill="#94a3b8" font-family="system-ui,sans-serif" font-size="20">Alexander Stephen Donahue · ORCID 0009-0006-8168-9648 · github.com/0thernes/clifford-radon-stabilizers</text>
</svg>
"""
    (MEDIA_DIR / "social-preview.svg").write_bytes(svg.replace("\r\n", "\n").encode("utf-8"))


def package_dist() -> None:
    DIST_DIR.mkdir(parents=True, exist_ok=True)
    src_pdf = PAPER_DIR / "main.pdf"
    if not src_pdf.exists():
        raise FileNotFoundError(f"Compiled PDF missing: {src_pdf}")
    dst_pdf = DIST_DIR / "clifford_radon_stabilizers.pdf"
    shutil.copy2(src_pdf, dst_pdf)

    # Create deterministic clean-room arXiv tarball (main.tex, references.bib, figures/*.pdf)
    tar_path = DIST_DIR / "arxiv_submission.tar.gz"
    files_to_pack = [
        (PAPER_DIR / "main.tex", "main.tex"),
        (PAPER_DIR / "references.bib", "references.bib"),
    ]
    for fig in sorted((PAPER_DIR / "figures").glob("*.pdf")):
        files_to_pack.append((fig, f"figures/{fig.name}"))
    with tar_path.open("wb") as raw_gz:
        with gzip.GzipFile(filename="", mode="wb", fileobj=raw_gz, mtime=1795737600) as gz:
            with tarfile.open(fileobj=gz, mode="w", format=tarfile.GNU_FORMAT) as tf:
                for src, arcname in files_to_pack:
                    ti = tf.gettarinfo(str(src), arcname=arcname)
                    ti.uid = 0
                    ti.gid = 0
                    ti.uname = ""
                    ti.gname = ""
                    ti.mtime = 1795737600  # deterministic timestamp
                    with src.open("rb") as f:
                        tf.addfile(ti, f)
    print(f"Packaged frozen PDF ({dst_pdf.stat().st_size} bytes) and arXiv tarball ({tar_path.stat().st_size} bytes)")


def generate_manifests() -> None:
    # 1. data/MANIFEST.sha256 (exclude timestamps.json, which seals MANIFEST.sha256 post-hoc)
    data_files = sorted(
        p for p in DATA_DIR.glob("*.json") if p.is_file() and p.name != "timestamps.json"
    )
    data_lines = [f"{sha256_file(p)}  {p.relative_to(ROOT).as_posix()}" for p in data_files]
    (DATA_DIR / "MANIFEST.sha256").write_bytes(("\n".join(data_lines) + "\n").encode("utf-8"))

    # 2. Root MANIFEST.sha256 (LF-normalized!) covering frozen dist, Lean sources, engines, paper, and data
    tracked: List[Path] = []
    for p in sorted((ROOT / "lean").rglob("*.lean")):
        if ".lake" not in p.parts:
            tracked.append(p)
    for extra in (
        ROOT / "lean" / "lakefile.toml",
        ROOT / "lean" / "lean-toolchain",
        ROOT / "lean" / "comparator.json",
        ROOT / "paper" / "main.tex",
        ROOT / "paper" / "references.bib",
        ROOT / "dist" / "clifford_radon_stabilizers.pdf",
        ROOT / "dist" / "arxiv_submission.tar.gz",
        ROOT / "CLAIMS.md",
        ROOT / "CITATION.cff",
        ROOT / "THIRD_PARTY_NOTICES.md",
    ):
        if extra.exists():
            tracked.append(extra)
    tracked.extend(sorted((PAPER_DIR / "figures").glob("*.pdf")))
    tracked.extend(data_files)
    for eng_src in sorted((ROOT / "engines").rglob("*")):
        if eng_src.is_file() and eng_src.suffix in {".rs", ".zig", ".c", ".cpp", ".asm", ".py", ".mjs", ".esk"}:
            if "target" not in eng_src.parts and ".zig-cache" not in eng_src.parts and ".pytest_cache" not in eng_src.parts:
                tracked.append(eng_src)

    # Deduplicate preserving sort order
    unique = sorted({p.resolve() for p in tracked}, key=lambda p: p.relative_to(ROOT.resolve()).as_posix())
    lines = [f"{sha256_file(p)}  {p.relative_to(ROOT.resolve()).as_posix()}" for p in unique]
    (ROOT / "MANIFEST.sha256").write_bytes(("\n".join(lines) + "\n").encode("utf-8"))
    print(f"Wrote LF-normalized MANIFEST.sha256 ({len(lines)} files) and data/MANIFEST.sha256 ({len(data_lines)} files)")


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify-only", action="store_true")
    args = parser.parse_args()

    verify_third_party_checksums()
    if args.verify_only:
        for mf in (ROOT / "MANIFEST.sha256", DATA_DIR / "MANIFEST.sha256"):
            for line in mf.read_text(encoding="utf-8").splitlines():
                if not line.strip():
                    continue
                digest, rel = line.split("  ", 1)
                got = sha256_file(ROOT / rel)
                if got != digest:
                    raise AssertionError(f"Checksum mismatch for {rel}: {got} != {digest}")
        print("All MANIFEST.sha256 and data/MANIFEST.sha256 entries verified intact!")
        return 0

    write_social_preview()
    package_dist()
    generate_manifests()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
