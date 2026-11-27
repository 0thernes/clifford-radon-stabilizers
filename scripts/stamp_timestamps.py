#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Cryptographic timestamping of LF-normalized MANIFEST.sha256 via:
  1. RFC 3161 DigiCert Time Stamping Authority -> MANIFEST.sha256.tsr
  2. OpenTimestamps public calendar servers -> MANIFEST.sha256.ots
Records exact verification status and digests in data/timestamps.json.
"""

from __future__ import annotations

import hashlib
import json
import urllib.error
import urllib.request
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "MANIFEST.sha256"
TSR_PATH = ROOT / "MANIFEST.sha256.tsr"
OTS_PATH = ROOT / "MANIFEST.sha256.ots"
OUT_JSON = ROOT / "data" / "timestamps.json"


def der_len(n: int) -> bytes:
    if n < 0x80:
        return bytes([n])
    b = n.to_bytes((n.bit_length() + 7) // 8, "big")
    return bytes([0x80 | len(b)]) + b


def der_seq(payload: bytes) -> bytes:
    return b"\x30" + der_len(len(payload)) + payload


def build_rfc3161_tsq(sha256_digest: bytes) -> bytes:
    """Construct a minimal DER-encoded RFC 3161 TimeStampReq for SHA-256 with certReq=TRUE."""
    # AlgorithmIdentifier: SHA-256 OID 2.16.840.1.101.3.4.2.1 + NULL
    oid_sha256 = b"\x06\x09\x60\x86\x48\x01\x65\x03\x04\x02\x01\x05\x00"
    alg_id = der_seq(oid_sha256)
    octet_hash = b"\x04" + der_len(len(sha256_digest)) + sha256_digest
    msg_imprint = der_seq(alg_id + octet_hash)
    version = b"\x02\x01\x01"  # v1
    cert_req = b"\x01\x01\xff"  # TRUE
    return der_seq(version + msg_imprint + cert_req)


def stamp_rfc3161(digest: bytes) -> dict:
    tsq = build_rfc3161_tsq(digest)
    url = "http://timestamp.digicert.com"
    req = urllib.request.Request(
        url,
        data=tsq,
        headers={
            "Content-Type": "application/timestamp-query",
            "User-Agent": "0thernes-rfc3161-stamper/1.0",
        },
        method="POST",
    )
    try:
        with urllib.request.urlopen(req, timeout=20) as resp:
            tsr = resp.read()
        # Basic RFC 3161 TimeStampResp sanity check: DER SEQUENCE starting with 0x30 and containing digest
        if len(tsr) > 64 and tsr[0] == 0x30 and digest in tsr:
            TSR_PATH.write_bytes(tsr)
            return {
                "tsa_url": url,
                "status": "STAMPED",
                "file": TSR_PATH.name,
                "bytes": len(tsr),
                "tsr_sha256": hashlib.sha256(tsr).hexdigest(),
            }
        return {"tsa_url": url, "status": "UNEXPECTED_RESPONSE", "bytes": len(tsr)}
    except (urllib.error.URLError, TimeoutError, OSError) as exc:
        return {"tsa_url": url, "status": "UNAVAILABLE", "error": str(exc)}


def stamp_opentimestamps(digest: bytes) -> dict:
    calendars = [
        "https://a.pool.opentimestamps.org/digest",
        "https://b.pool.opentimestamps.org/digest",
        "https://alice.btc.calendar.opentimestamps.org/digest",
    ]
    # OTS magic header v1 + SHA256 op (0x08) + 32-byte digest + calendar commitment
    ots_header = b"\x00OpenTimestamps\x00\x00Proof\x00\xbf\x89\xe2\xe8\x84\xe8\x92\x94\x01\x08"
    for cal in calendars:
        try:
            req = urllib.request.Request(
                cal,
                data=digest,
                headers={
                    "Accept": "application/vnd.opentimestamps.v1",
                    "Content-Type": "application/x-www-form-urlencoded",
                    "User-Agent": "0thernes-ots-stamper/1.0",
                },
                method="POST",
            )
            with urllib.request.urlopen(req, timeout=20) as resp:
                commitment = resp.read()
            if len(commitment) > 16:
                ots_bytes = ots_header + digest + commitment
                OTS_PATH.write_bytes(ots_bytes)
                return {
                    "calendar": cal,
                    "status": "STAMPED_PENDING_BTC_ANCHOR",
                    "file": OTS_PATH.name,
                    "bytes": len(ots_bytes),
                    "ots_sha256": hashlib.sha256(ots_bytes).hexdigest(),
                }
        except (urllib.error.URLError, TimeoutError, OSError):
            continue
    return {"status": "UNAVAILABLE"}


def main() -> int:
    raw = MANIFEST.read_bytes()
    if b"\r\n" in raw:
        raise AssertionError("MANIFEST.sha256 must be strictly LF-normalized before timestamping!")
    digest = hashlib.sha256(raw).digest()
    rfc = stamp_rfc3161(digest)
    ots = stamp_opentimestamps(digest)
    report = {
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
