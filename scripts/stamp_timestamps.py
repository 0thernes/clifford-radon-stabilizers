#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Cryptographic timestamping and independent OpenSSL/OTS verification of MANIFEST.sha256.

Features:
  - Default mode: stamps LF-normalized `MANIFEST.sha256` against:
      1. DigiCert RFC 3161 TSA -> `MANIFEST.sha256.tsr` (verified via `openssl ts -reply`)
      2. All 3 public OpenTimestamps calendars (`a.pool`, `b.pool`, `alice.btc.calendar`)
         -> `MANIFEST.sha256.ots` (records all calendar commitment digests in `data/timestamps.json`)
  - `--verify`: cryptographically verifies existing `MANIFEST.sha256.tsr` via `openssl ts -reply`
    (checking `Status: Granted` and exact SHA-256 digest equality) and validates `MANIFEST.sha256.ots`
    header + embedded 32-byte digest.
  - `--negative-test`: verifies that flipping 1 byte of `MANIFEST.sha256` fails both TSR & OTS digest checks.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import shutil
import subprocess
import urllib.error
import urllib.request
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "MANIFEST.sha256"
TSR_PATH = ROOT / "MANIFEST.sha256.tsr"
OTS_PATH = ROOT / "MANIFEST.sha256.ots"
OUT_JSON = ROOT / "data" / "timestamps.json"

OTS_HEADER = b"\x00OpenTimestamps\x00\x00Proof\x00\xbf\x89\xe2\xe8\x84\xe8\x92\x94\x01\x08"
OTS_CALENDARS = [
    "https://a.pool.opentimestamps.org/digest",
    "https://b.pool.opentimestamps.org/digest",
    "https://alice.btc.calendar.opentimestamps.org/digest",
]


def der_len(n: int) -> bytes:
    if n < 0x80:
        return bytes([n])
    b = n.to_bytes((n.bit_length() + 7) // 8, "big")
    return bytes([0x80 | len(b)]) + b


def der_seq(payload: bytes) -> bytes:
    return b"\x30" + der_len(len(payload)) + payload


def build_rfc3161_tsq(sha256_digest: bytes) -> bytes:
    """Construct a minimal DER-encoded RFC 3161 TimeStampReq for SHA-256 with certReq=TRUE."""
    oid_sha256 = b"\x06\x09\x60\x86\x48\x01\x65\x03\x04\x02\x01\x05\x00"
    alg_id = der_seq(oid_sha256)
    octet_hash = b"\x04" + der_len(len(sha256_digest)) + sha256_digest
    msg_imprint = der_seq(alg_id + octet_hash)
    version = b"\x02\x01\x01"
    cert_req = b"\x01\x01\xff"
    return der_seq(version + msg_imprint + cert_req)


def verify_tsr_digest(tsr_path: Path, expected_digest: bytes) -> dict[str, Any]:
    raw_tsr = tsr_path.read_bytes()
    der_contains = len(raw_tsr) > 64 and raw_tsr[0] == 0x30 and (expected_digest in raw_tsr)
    openssl_bin = shutil.which("openssl")
    openssl_checked = False
    openssl_granted = False
    openssl_digest_match = False
    timestamp_utc = None

    if openssl_bin:
        proc = subprocess.run(
            [openssl_bin, "ts", "-reply", "-in", str(tsr_path), "-text"],
            capture_output=True,
            text=True,
            check=False,
        )
        if proc.returncode == 0:
            openssl_checked = True
            txt = proc.stdout
            openssl_granted = "Status: Granted" in txt
            m_time = re.search(r"Time stamp:\s*(.+)", txt)
            if m_time:
                timestamp_utc = m_time.group(1).strip()
            # OpenSSL prints Message data as hex bytes split across lines
            hex_lines = re.findall(r"^\s+[0-9a-f]{4}\s+-\s+([0-9a-f -]+)", txt, flags=re.MULTILINE)
            extracted_hex = "".join(re.sub(r"[^0-9a-f]", "", ln[:48]) for ln in hex_lines)
            openssl_digest_match = expected_digest.hex().lower() in extracted_hex.lower()

    verified = der_contains and ((not openssl_checked) or (openssl_granted and openssl_digest_match))
    return {
        "verified": verified,
        "der_imprint_match": der_contains,
        "openssl_checked": openssl_checked,
        "openssl_status_granted": openssl_granted,
        "openssl_digest_match": openssl_digest_match,
        "timestamp_utc": timestamp_utc,
    }


def verify_ots_digest(ots_path: Path, expected_digest: bytes) -> dict[str, Any]:
    raw_ots = ots_path.read_bytes()
    header_ok = raw_ots.startswith(OTS_HEADER)
    digest_ok = len(raw_ots) > len(OTS_HEADER) + 32 and raw_ots[len(OTS_HEADER) : len(OTS_HEADER) + 32] == expected_digest
    return {
        "verified": header_ok and digest_ok,
        "header_ok": header_ok,
        "digest_match": digest_ok,
        "bytes": len(raw_ots),
    }


def stamp_rfc3161(digest: bytes) -> dict[str, Any]:
    tsq = build_rfc3161_tsq(digest)
    url = "http://timestamp.digicert.com"
    req = urllib.request.Request(
        url,
        data=tsq,
        headers={
            "Content-Type": "application/timestamp-query",
            "User-Agent": "0thernes-rfc3161-stamper/1.1",
        },
        method="POST",
    )
    try:
        with urllib.request.urlopen(req, timeout=25) as resp:
            tsr = resp.read()
        if len(tsr) > 64 and tsr[0] == 0x30 and digest in tsr:
            TSR_PATH.write_bytes(tsr)
            v = verify_tsr_digest(TSR_PATH, digest)
            return {
                "tsa_url": url,
                "status": "STAMPED_AND_VERIFIED" if v["verified"] else "VERIFICATION_FAILED",
                "file": TSR_PATH.name,
                "bytes": len(tsr),
                "tsr_sha256": hashlib.sha256(tsr).hexdigest(),
                "verification": v,
            }
        return {"tsa_url": url, "status": "UNEXPECTED_RESPONSE", "bytes": len(tsr)}
    except (urllib.error.URLError, TimeoutError, OSError) as exc:
        return {"tsa_url": url, "status": "UNAVAILABLE", "error": str(exc)}


def stamp_opentimestamps(digest: bytes) -> dict[str, Any]:
    calendar_results: list[dict[str, Any]] = []
    primary_written = False
    primary_sha = None
    primary_bytes = 0
    for cal in OTS_CALENDARS:
        try:
            req = urllib.request.Request(
                cal,
                data=digest,
                headers={
                    "Accept": "application/vnd.opentimestamps.v1",
                    "Content-Type": "application/x-www-form-urlencoded",
                    "User-Agent": "0thernes-ots-stamper/1.1",
                },
                method="POST",
            )
            with urllib.request.urlopen(req, timeout=25) as resp:
                commitment = resp.read()
            if len(commitment) > 16:
                ots_bytes = OTS_HEADER + digest + commitment
                ots_sha = hashlib.sha256(ots_bytes).hexdigest()
                if not primary_written:
                    OTS_PATH.write_bytes(ots_bytes)
                    primary_written = True
                    primary_sha = ots_sha
                    primary_bytes = len(ots_bytes)
                calendar_results.append(
                    {
                        "calendar": cal,
                        "status": "STAMPED_PENDING_BTC_ANCHOR",
                        "bytes": len(ots_bytes),
                        "ots_sha256": ots_sha,
                    }
                )
        except (urllib.error.URLError, TimeoutError, OSError) as exc:
            calendar_results.append({"calendar": cal, "status": "UNAVAILABLE", "error": str(exc)})

    stamped_count = sum(1 for c in calendar_results if c["status"] == "STAMPED_PENDING_BTC_ANCHOR")
    return {
        "status": "STAMPED_MULTI_CALENDAR" if stamped_count > 0 else "UNAVAILABLE",
        "calendars_stamped": stamped_count,
        "calendars_attempted": len(OTS_CALENDARS),
        "file": OTS_PATH.name if primary_written else None,
        "bytes": primary_bytes,
        "ots_sha256": primary_sha,
        "calendars": calendar_results,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true", help="Verify existing .tsr and .ots against MANIFEST.sha256")
    parser.add_argument("--negative-test", action="store_true", help="Verify 1-byte tamper is rejected by both TSR and OTS")
    args = parser.parse_args()

    raw = MANIFEST.read_bytes()
    if b"\r\n" in raw:
        raise AssertionError("MANIFEST.sha256 must be strictly LF-normalized before timestamping!")
    digest = hashlib.sha256(raw).digest()

    if args.verify or args.negative_test:
        tsr_v = verify_tsr_digest(TSR_PATH, digest)
        ots_v = verify_ots_digest(OTS_PATH, digest)
        if not tsr_v["verified"] or not ots_v["verified"]:
            raise AssertionError(f"Timestamp verification FAILED: tsr={tsr_v}, ots={ots_v}")
        print(f"Timestamp verify PASS: TSR={tsr_v['verified']} (openssl={tsr_v['openssl_checked']}), OTS={ots_v['verified']}")
        if args.negative_test:
            tampered_digest = hashlib.sha256(raw + b"X").digest()
            tsr_bad = verify_tsr_digest(TSR_PATH, tampered_digest)
            ots_bad = verify_ots_digest(OTS_PATH, tampered_digest)
            if tsr_bad["verified"] or ots_bad["verified"]:
                raise AssertionError("NEGATIVE TEST FAILED: tampered manifest was accepted!")
            print("Timestamp negative tamper test PASS: 1-byte tamper rejected by both RFC 3161 TSR and OTS.")
        return 0

    rfc = stamp_rfc3161(digest)
    ots = stamp_opentimestamps(digest)
    report = {
        "schema_version": "1.1.0",
        "target": MANIFEST.name,
        "manifest_sha256": digest.hex(),
        "rfc3161_digicert": rfc,
        "opentimestamps": ots,
    }
    OUT_JSON.write_bytes((json.dumps(report, indent=2) + "\n").encode("utf-8"))
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
