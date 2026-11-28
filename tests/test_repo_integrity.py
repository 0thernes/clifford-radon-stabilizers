# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Repository integrity, Build Standard v1.2.0 schema validation, golden-value,
regression (B07), metamorphic (B14), and link-integrity test suite."""

from __future__ import annotations

import json
import math
import re
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]


def test_a08_single_version_consistency() -> None:
    """Build Standard A08: VERSION matches CHANGELOG.md, CITATION.cff, codemeta.json, formalization.yaml."""
    version = (ROOT / "VERSION").read_text(encoding="utf-8").strip()
    assert re.match(r"^\d+\.\d+\.\d+$", version), f"Invalid semver: {version}"

    changelog = (ROOT / "CHANGELOG.md").read_text(encoding="utf-8")
    assert f"## [{version}]" in changelog, f"CHANGELOG.md missing section for {version}"

    cff = (ROOT / "CITATION.cff").read_text(encoding="utf-8")
    assert f'version: "{version}"' in cff, f"CITATION.cff version mismatch ({version})"

    codemeta = json.loads((ROOT / "codemeta.json").read_text(encoding="utf-8"))
    assert codemeta["version"] == version, f"codemeta.json version mismatch ({version})"

    form_yaml = (ROOT / "formalization.yaml").read_text(encoding="utf-8")
    assert 'version: "v0.4"' in form_yaml, "formalization.yaml must declare Palomar schema v0.4"
    assert f'release_version: "{version}"' in form_yaml, f"formalization.yaml release_version mismatch ({version})"


def test_repo_yaml_validates_against_draft_2020_12_schema() -> None:
    """Validate repo.yaml against repo-standard.schema.json (Draft 2020-12)."""
    yaml = pytest.importorskip("yaml")
    jsonschema = pytest.importorskip("jsonschema")

    schema = json.loads((ROOT / "repo-standard.schema.json").read_text(encoding="utf-8"))
    repo_doc = yaml.safe_load((ROOT / "repo.yaml").read_text(encoding="utf-8"))
    validator = jsonschema.Draft202012Validator(schema)
    errors = list(validator.iter_errors(repo_doc))
    assert not errors, "repo.yaml schema errors:\n" + "\n".join(str(e) for e in errors)


def test_r4_no_banned_files_and_no_unformed_llc() -> None:
    """Build Standard R4 + Identity discipline: zero banned files and zero '0thernes LLC' claims."""
    banned = [
        ".github/dependabot.yml",
        ".github/renovate.json",
        "renovate.json",
        ".github/pull_request_template.md",
        ".github/PULL_REQUEST_TEMPLATE.md",
        ".github/copilot-instructions.md",
        ".github/FUNDING.yml",
        ".coderabbit.yaml",
    ]
    for rel in banned:
        assert not (ROOT / rel).exists(), f"R4 banned file present: {rel}"

    for ext in ("*.md", "*.tex", "*.cff", "*.json", "*.yaml", "*.yml", "*.html", "*.txt"):
        for path in ROOT.rglob(ext):
            if any(part in {".git", ".lake", "target", ".zig-cache", "third_party"} for part in path.parts):
                continue
            txt = path.read_text(encoding="utf-8", errors="ignore")
            assert "0thernes LLC" not in txt, f"Unformed LLC string found in {path.relative_to(ROOT)}"


def test_b08_golden_cross_engine_and_stats_invariants() -> None:
    """Build Standard B08: golden numerical/algebraic invariants across frozen data/*.json."""
    cross = json.loads((ROOT / "data" / "cross_engine_verification.json").read_text(encoding="utf-8"))
    assert cross["status"] == "PASS"
    assert cross["engines_count"] == 10
    assert cross["differential_agreement"] is True

    # Golden RT-01 regression: exact SRE M_2(|CCZ_2>) = log2(32/11), NOT 16/7
    exact_m2 = math.log2(32.0 / 11.0)
    assert abs(cross["engines"]["c11"]["sre_m2_invariance"]["m2_3q"] - exact_m2) < 1e-12
    assert abs(cross["engines"]["moonlab"]["sre_m2_invariance"]["m2_3q_ccz2"] - exact_m2) < 1e-12
    assert abs(cross["engines"]["eshkol"]["checks"]["SRE_M2_CCZ2"]["computed"] - exact_m2) < 1e-12

    # Golden RT-02 regression: 2-gon ring (L=2) level == p - 1 while segment == p
    for row in cross["engines"]["cpp23"]["reports"]:
        p = row["p"]
        assert row["level_typeI"] == p + 1
        assert row["level_typeIII"] == 3
        assert row["carry_seg_L3"] == p
        assert row["carry_ring_L3"] == p
        assert row["carry_ring_L2"] == p - 1

    # Golden RT-09 regression: p = 3 has verified 4-ancilla Z/9Z witness
    assert cross["engines"]["python_oracle"]["p3_4ancilla_cubic"]["pass"] is True

    # Golden stats study B28-B31 check
    stats = json.loads((ROOT / "data" / "stats_study.json").read_text(encoding="utf-8"))
    assert stats["status"] == "PASS"
    assert stats["n_seeds"] >= 20
    assert stats["calibration_checks"]["H0_true_null_not_spuriously_rejected"] is True
    assert stats["calibration_checks"]["H1_magic_signal_rejected"] is True
    assert stats["calibration_checks"]["H2_syndrome_fault_detection_rejected"] is True


def test_b07_markdown_relative_links_not_broken() -> None:
    """Verify relative links inside root Markdown governance files resolve to existing files."""
    link_re = re.compile(r"\[[^\]]+\]\(([^)]+)\)")
    for md in (ROOT / "README.md", ROOT / "CLAIMS.md", ROOT / "LIMITATIONS.md", ROOT / "AGENTS.md"):
        if not md.exists():
            continue
        text = md.read_text(encoding="utf-8")
        for m in link_re.finditer(text):
            target = m.group(1).strip()
            if target.startswith(("http://", "https://", "mailto:", "#")):
                continue
            rel_part = target.split("#", 1)[0]
            if not rel_part:
                continue
            assert (md.parent / rel_part).exists(), f"Broken link in {md.name}: {target}"
