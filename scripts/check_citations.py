#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Live citation & retraction verifier for paper/references.bib via Crossref and arXiv APIs."""

from __future__ import annotations

import json
import re
import sys
import urllib.error
import urllib.request
from pathlib import Path
from typing import Dict, List


ROOT = Path(__file__).resolve().parents[1]
BIB_PATH = ROOT / "paper" / "references.bib"
OUT_PATH = ROOT / "data" / "citation_audit.json"
UA = "0thernes-citation-audit/1.0 (mailto:0_0@0thernes.art)"


def query_crossref(doi: str) -> Dict[str, object]:
    url = f"https://api.crossref.org/works/{doi}"
    req = urllib.request.Request(url, headers={"User-Agent": UA})
    with urllib.request.urlopen(req, timeout=20) as resp:
        msg = json.loads(resp.read().decode("utf-8"))["message"]
    yr = (msg.get("published-print") or msg.get("published-online") or msg.get("issued") or {}).get(
        "date-parts", [[None]]
    )[0][0]
    authors = [a.get("family", "") for a in msg.get("author", [])]
    title = (msg.get("title") or [""])[0]
    journal = (msg.get("container-title") or [""])[0]
    vol = msg.get("volume", "")
    page = msg.get("page", "")
    # Check Crossref retraction / update-to flags
    updates = msg.get("update-to") or []
    updated_by = msg.get("updated-by") or []
    retracted = any(
        "retract" in str(u.get("type", "")).lower() or "retract" in str(u.get("label", "")).lower()
        for u in (updates + updated_by)
    )
    return {
        "doi": doi,
        "title": title,
        "authors": authors,
        "year": yr,
        "journal": journal,
        "volume": vol,
        "page": page,
        "retracted": retracted,
        "verified": True,
    }


def query_arxiv(eprint: str) -> Dict[str, object]:
    url = f"https://export.arxiv.org/api/query?id_list={eprint}"
    req = urllib.request.Request(url, headers={"User-Agent": UA})
    with urllib.request.urlopen(req, timeout=20) as resp:
        xml = resp.read().decode("utf-8", errors="replace")
    ok = "<entry>" in xml and eprint.split("v")[0] in xml
    title_m = re.findall(r"<title>(.*?)</title>", xml, flags=re.S)
    title = " ".join(title_m[1].split()) if len(title_m) > 1 else ""
    return {"eprint": eprint, "title": title, "retracted": False, "verified": ok}


def main() -> int:
    if "--probe-defaults" in sys.argv[1:]:
        dois = [
            "10.1038/46503",
            "10.1103/PhysRevA.95.012329",
            "10.1103/PhysRevA.77.042313",
            "10.1007/BF02096988",
            "10.1103/PhysRevB.87.125114",
            "10.1103/PhysRevB.90.235137",
            "10.1103/PhysRevB.91.165119",
            "10.1103/PhysRevLett.128.050402",
            "10.1007/BF02193559",
            "10.1098/rspa.1984.0023",
            "10.1103/PhysRevA.71.022316",
            "10.1103/PhysRevX.2.041021",
            "10.1007/978-3-030-79876-5_37",
            "10.1103/PhysRevB.87.155114",
        ]
        results = []
        for d in dois:
            info = query_crossref(d)
            results.append(info)
            print(f"OK | {d} | {info['year']} | {','.join(info['authors'][:3])} | {info['journal']} {info['volume']}:{info['page']} | {info['title'][:60]} | retracted={info['retracted']}")
        arx = query_arxiv("2610.00464v1")
        print(f"ARXIV | {arx['eprint']} | ok={arx['verified']} | {arx['title'][:70]}")
        return 0

    text = BIB_PATH.read_text(encoding="utf-8")
    dois = re.findall(r"doi\s*=\s*\{([^}]+)\}", text)
    eprints = re.findall(r"eprint\s*=\s*\{([^}]+)\}", text)
    checked: List[Dict[str, object]] = []
    all_ok = True
    for d in dois:
        try:
            info = query_crossref(d.strip())
            if info["retracted"]:
                all_ok = False
            checked.append(info)
        except (urllib.error.URLError, TimeoutError, KeyError) as exc:
            all_ok = False
            checked.append({"doi": d, "verified": False, "error": str(exc)})
    for ep in eprints:
        try:
            info = query_arxiv(ep.strip())
            if not info["verified"]:
                all_ok = False
            checked.append(info)
        except (urllib.error.URLError, TimeoutError) as exc:
            all_ok = False
            checked.append({"eprint": ep, "verified": False, "error": str(exc)})

    OUT_PATH.parent.mkdir(parents=True, exist_ok=True)
    report = {
        "bib_file": str(BIB_PATH.relative_to(ROOT)),
        "total_checked": len(checked),
        "all_verified_non_retracted": all_ok,
        "entries": checked,
    }
    OUT_PATH.write_bytes((json.dumps(report, indent=2) + "\n").encode("utf-8"))
    print(f"Citation audit: {len(checked)} entries checked, all_verified_non_retracted={all_ok}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
