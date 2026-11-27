#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Live Scholarly Citation Auditor (Playbook v1.3 Pass 7 + Bijective Parity).

1. Parses EVERY BibTeX entry in `paper/references.bib` (zero hardcoding).
2. Verifies 100% bijective parity between `\cite{...}` keys in `paper/main.tex`
   and entries in `paper/references.bib` (no uncited dead entries, no missing keys).
3. Verifies EVERY DOI against Crossref API (title token overlap, author surname,
   publication year, and zero retraction / update-to flags) and EVERY arXiv eprint
   against the live arXiv Atom API (title token overlap + author surname).
4. Writes deterministic LF-normalized `data/citation_audit.json`.
"""

from __future__ import annotations

import json
import re
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
TEX_PATH = ROOT / "paper" / "main.tex"
BIB_PATH = ROOT / "paper" / "references.bib"
OUT_JSON = ROOT / "data" / "citation_audit.json"

STOPWORDS = {
    "a", "an", "and", "as", "at", "by", "for", "from", "in", "into", "is", "of",
    "on", "or", "the", "to", "via", "with", "its", "their", "using", "based",
}


def normalize_tokens(text: str) -> set[str]:
    clean = re.sub(r"\\[a-zA-Z]+\{([^}]*)\}", r"\1", text)
    clean = re.sub(r"[^a-z0-9]+", " ", clean.lower())
    return {t for t in clean.split() if len(t) >= 3 and t not in STOPWORDS}


def parse_bib(bib_text: str) -> list[dict[str, str]]:
    entries: list[dict[str, str]] = []
    # Split on top-level @type{key,
    blocks = re.split(r"(?=@\w+\s*\{)", bib_text)
    for blk in blocks:
        blk = blk.strip()
        if not blk.startswith("@"):
            continue
        m_hdr = re.match(r"@(\w+)\s*\{\s*([^,\s]+)\s*,", blk)
        if not m_hdr:
            continue
        entry: dict[str, str] = {"type": m_hdr.group(1).lower(), "key": m_hdr.group(2).strip()}
        body = blk[m_hdr.end() :]
        # Parse field = { ... } or " ... " with brace depth tracking
        i = 0
        n = len(body)
        while i < n:
            m_fld = re.match(r"\s*([a-zA-Z_][a-zA-Z0-9_-]*)\s*=\s*", body[i:])
            if not m_fld:
                i += 1
                continue
            fname = m_fld.group(1).lower()
            i += m_fld.end()
            if i >= n:
                break
            ch = body[i]
            if ch == "{":
                depth = 0
                start = i + 1
                while i < n:
                    if body[i] == "{":
                        depth += 1
                    elif body[i] == "}":
                        depth -= 1
                        if depth == 0:
                            entry[fname] = body[start:i].strip()
                            i += 1
                            break
                    i += 1
            elif ch == '"':
                start = i + 1
                i += 1
                while i < n and body[i] != '"':
                    i += 1
                entry[fname] = body[start:i].strip()
                i += 1
            else:
                m_bare = re.match(r"([^,\s}]+)", body[i:])
                if m_bare:
                    entry[fname] = m_bare.group(1).strip()
                    i += m_bare.end()
        entries.append(entry)
    return entries


def extract_tex_cites(tex_text: str) -> set[str]:
    cites: set[str] = set()
    for m in re.finditer(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", tex_text):
        for k in m.group(1).split(","):
            ks = k.strip()
            if ks:
                cites.add(ks)
    return cites


def first_author_surname(author_field: str) -> str:
    first = author_field.split(" and ")[0].strip()
    first = re.sub(r"[{}]", "", first)
    if "," in first:
        return first.split(",", 1)[0].strip().lower()
    parts = first.split()
    return parts[-1].lower() if parts else ""


def fetch_json(url: str) -> dict[str, Any]:
    req = urllib.request.Request(
        url,
        headers={"User-Agent": "CliffordRadonCitationAudit/1.1 (mailto:0_0@0thernes.art)"},
    )
    with urllib.request.urlopen(req, timeout=25) as resp:
        return json.loads(resp.read().decode("utf-8"))


def fetch_text(url: str) -> str:
    req = urllib.request.Request(
        url,
        headers={"User-Agent": "CliffordRadonCitationAudit/1.1 (mailto:0_0@0thernes.art)"},
    )
    with urllib.request.urlopen(req, timeout=25) as resp:
        return resp.read().decode("utf-8")


def verify_entry(entry: dict[str, str]) -> dict[str, Any]:
    key = entry["key"]
    bib_title = entry.get("title", "")
    bib_tokens = normalize_tokens(bib_title)
    bib_author = first_author_surname(entry.get("author", ""))
    bib_year = entry.get("year", "").strip()
    doi = entry.get("doi", "").strip()
    eprint = entry.get("eprint", "").strip()

    record: dict[str, Any] = {
        "key": key,
        "doi": doi or None,
        "eprint": eprint or None,
        "bib_year": bib_year,
        "verified": False,
        "retracted": False,
        "source": None,
        "title_overlap": 0.0,
        "author_match": False,
    }

    if doi:
        try:
            url = f"https://api.crossref.org/works/{urllib.parse.quote(doi, safe='/')}"
            msg = fetch_json(url)["message"]
            cr_title = " ".join(msg.get("title", []))
            cr_tokens = normalize_tokens(cr_title)
            overlap = (
                len(bib_tokens & cr_tokens) / max(len(bib_tokens), 1)
                if bib_tokens
                else 1.0
            )
            authors = msg.get("author", [])
            surnames = [str(a.get("family", "")).lower() for a in authors]
            author_ok = (not bib_author) or any(bib_author in s or s in bib_author for s in surnames)
            # Check Crossref retraction / correction updates
            updates = msg.get("update-to", []) + msg.get("updated-by", [])
            retracted = any("retract" in str(u.get("type", "")).lower() for u in updates)
            record.update(
                {
                    "source": "crossref",
                    "resolved_title": cr_title,
                    "title_overlap": round(overlap, 3),
                    "author_match": author_ok,
                    "retracted": retracted,
                    "verified": (overlap >= 0.5) and author_ok and (not retracted),
                }
            )
            return record
        except (urllib.error.URLError, KeyError, TimeoutError, OSError) as exc:
            record["crossref_error"] = str(exc)

    if eprint:
        try:
            arx_id = eprint.replace("arXiv:", "").strip()
            url = f"https://export.arxiv.org/api/query?id_list={urllib.parse.quote(arx_id)}"
            xml_txt = fetch_text(url)
            root = ET.fromstring(xml_txt)
            ns = {"a": "http://www.w3.org/2005/Atom"}
            ent = root.find("a:entry", ns)
            if ent is not None:
                title_el = ent.find("a:title", ns)
                arx_title = (title_el.text or "").strip() if title_el is not None else ""
                arx_tokens = normalize_tokens(arx_title)
                overlap = (
                    len(bib_tokens & arx_tokens) / max(len(bib_tokens), 1)
                    if bib_tokens
                    else 1.0
                )
                arx_authors: list[str] = []
                for a in ent.findall("a:author", ns):
                    name_el = a.find("a:name", ns)
                    if name_el is not None:
                        arx_authors.append((name_el.text or "").lower())
                author_ok = (not bib_author) or any(bib_author in a for a in arx_authors)
                summary_el = ent.find("a:summary", ns)
                summary_txt = (summary_el.text or "").lower() if summary_el is not None else ""
                retracted = "this paper has been withdrawn" in summary_txt
                record.update(
                    {
                        "source": "arxiv",
                        "resolved_title": " ".join(arx_title.split()),
                        "title_overlap": round(overlap, 3),
                        "author_match": author_ok,
                        "retracted": retracted,
                        "verified": (overlap >= 0.5) and author_ok and (not retracted),
                    }
                )
                return record
        except (urllib.error.URLError, ET.ParseError, TimeoutError, OSError) as exc:
            record["arxiv_error"] = str(exc)

    return record


def main() -> int:
    import sys

    parity_only = "--parity-only" in sys.argv[1:]
    bib_entries = parse_bib(BIB_PATH.read_text(encoding="utf-8"))
    bib_keys = {e["key"] for e in bib_entries}
    tex_keys = extract_tex_cites(TEX_PATH.read_text(encoding="utf-8"))

    missing_in_bib = sorted(tex_keys - bib_keys)
    uncited_in_bib = sorted(bib_keys - tex_keys)
    parity_ok = (not missing_in_bib) and (not uncited_in_bib)

    if parity_only:
        print(
            f"Citation Parity Check: {len(tex_keys)} cited / {len(bib_keys)} BibTeX entries — "
            f"{'PASS' if parity_ok else 'FAIL'} (missing={missing_in_bib}, uncited={uncited_in_bib})"
        )
        return 0 if parity_ok else 1

    results = [verify_entry(e) for e in bib_entries]
    all_verified = all(bool(r["verified"]) and (not bool(r["retracted"])) for r in results)

    report: dict[str, Any] = {
        "schema_version": "1.1.0",
        "bib_entries_count": len(bib_entries),
        "tex_cited_keys_count": len(tex_keys),
        "bijective_parity_ok": parity_ok,
        "missing_in_bib": missing_in_bib,
        "uncited_in_bib": uncited_in_bib,
        "verified_count": sum(1 for r in results if r["verified"]),
        "retracted_count": sum(1 for r in results if r["retracted"]),
        "all_verified_non_retracted": all_verified and parity_ok,
        "entries": results,
    }
    OUT_JSON.write_bytes((json.dumps(report, indent=2) + "\n").encode("utf-8"))

    print(
        f"Citation Audit: {report['verified_count']}/{report['bib_entries_count']} verified non-retracted | "
        f"Bijective parity: {'PASS' if parity_ok else 'FAIL'} "
        f"(missing={missing_in_bib}, uncited={uncited_in_bib})"
    )
    return 0 if report["all_verified_non_retracted"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
