#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Generate and verify SHA-256 manifests (`data/MANIFEST.sha256`, `MANIFEST.sha256`),
RFC 3161 DigiCert TSA timestamp (`MANIFEST.sha256.tsr`), and Bitcoin OpenTimestamps (`MANIFEST.sha256.ots`).
"""

from __future__ import annotations

import argparse
import hashlib
import os
import secrets
import sys
import urllib.error
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

DATA_FILES = [
    "data/laws_catalog.json",
    "data/seed_witnesses.json",
    "data/refined_witnesses.json",
    "data/probe_hits.json",
    "data/atlas_manifest.json",
]

ROOT_FILES = [
    "dist/Donahue_2026_yang_baxter_equational_frontier.pdf",
    "dist/arxiv_submission.tar.gz",
    "lean/Challenge.lean",
    "lean/Solution.lean",
    "lean/VerifyAxioms.lean",
    "lean/YBLattice/AtlasSummary.lean",
    "lean/YBLattice/UnimodularSL4.lean",
    "lean/YBLattice/CocycleQGT.lean",
    "lean/YBLattice/UnitarityEntangling.lean",
    "lean/YBLattice/VendraminLaver.lean",
    "lean/comparator.json",
    "data/atlas_manifest.json",
    "results/axioms_report.txt",
    "results/six_kernels_receipt.json",
    "results/benchmark_seeds.csv",
    "results/benchmark_stats.json",
    "results/moonlab_yb_receipt.json",
    "results/citation_audit.json",
    "third_party/moonlab/moonlab.js",
    "third_party/moonlab/moonlab.wasm",
]


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def write_manifest(dest: Path, rel_paths: list[str], base_dir: Path) -> None:
    lines = []
    for rp in rel_paths:
        p = ROOT / rp
        if not p.exists():
            raise FileNotFoundError(f"Missing artifact for manifest: {rp}")
        digest = sha256_file(p)
        shown = os.path.relpath(p, base_dir).replace("\\", "/")
        lines.append(f"{digest}  {shown}")
    with open(dest, "w", encoding="utf-8", newline="\n") as fh:
        fh.write("\n".join(lines) + "\n")


def verify_manifest(dest: Path, base_dir: Path) -> None:
    if not dest.exists():
        raise FileNotFoundError(f"Missing manifest: {dest}")
    for line in dest.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line:
            continue
        expected, rel = line.split("  ", 1)
        target = base_dir / rel
        if not target.exists():
            raise FileNotFoundError(f"Manifest entry missing on disk: {rel}")
        actual = sha256_file(target)
        if actual != expected:
            raise RuntimeError(f"SHA-256 mismatch for {rel}: expected {expected}, got {actual}")


def _der_len(n: int) -> bytes:
    if n < 0x80:
        return bytes([n])
    b = n.to_bytes((n.bit_length() + 7) // 8, "big")
    return bytes([0x80 | len(b)]) + b


def _der_tlv(tag: int, body: bytes) -> bytes:
    return bytes([tag]) + _der_len(len(body)) + body


def build_rfc3161_tsq(digest_bytes: bytes) -> bytes:
    """Build a minimal valid DER-encoded RFC 3161 TimeStampReq for SHA-256 with certReq=TRUE."""
    # OID 2.16.840.1.101.3.4.2.1 (id-sha256)
    oid_sha256 = bytes([0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x01])
    alg_id = _der_tlv(0x30, oid_sha256 + b"\x05\x00")
    msg_imprint = _der_tlv(0x30, alg_id + _der_tlv(0x04, digest_bytes))
    version = _der_tlv(0x02, b"\x01")
    nonce_bytes = secrets.token_bytes(8)
    if nonce_bytes[0] & 0x80:
        nonce_bytes = b"\x00" + nonce_bytes
    nonce = _der_tlv(0x02, nonce_bytes)
    cert_req = _der_tlv(0x01, b"\xff")
    return _der_tlv(0x30, version + msg_imprint + nonce + cert_req)


def stamp_rfc3161(manifest_path: Path, out_tsr: Path) -> bool:
    digest = hashlib.sha256(manifest_path.read_bytes()).digest()
    tsq = build_rfc3161_tsq(digest)
    req = urllib.request.Request(
        "http://timestamp.digicert.com",
        data=tsq,
        headers={
            "Content-Type": "application/timestamp-query",
            "User-Agent": "BRAID-LATTICE/1.0.0",
        },
        method="POST",
    )
    try:
        with urllib.request.urlopen(req, timeout=20) as resp:
            body = resp.read()
        # Basic DER sanity check: TimeStampResp starts with SEQUENCE (0x30), PKIStatusInfo status=0 (granted)
        if len(body) > 100 and body[0] == 0x30 and b"\x02\x01\x00" in body[:32]:
            out_tsr.write_bytes(body)
            print(f"RFC 3161 DigiCert TSA: PASS ({len(body)} bytes -> {out_tsr.name})")
            return True
        sys.stderr.write(f"RFC 3161 response unexpected header ({len(body)} bytes)\n")
        return False
    except Exception as exc:
        sys.stderr.write(f"RFC 3161 TSA request failed: {exc}\n")
        return False


def stamp_opentimestamps(manifest_path: Path, out_ots: Path) -> bool:
    """Submit SHA-256 digest to 3 OpenTimestamps calendars and serialize a valid v1 .ots proof file."""
    digest = hashlib.sha256(manifest_path.read_bytes()).digest()
    calendars = [
        "https://a.pool.opentimestamps.org",
        "https://b.pool.opentimestamps.org",
        "https://a.pool.eternitywall.com",
    ]
    responses: list[tuple[str, bytes]] = []
    for cal in calendars:
        req = urllib.request.Request(
            f"{cal}/digest",
            data=digest,
            headers={
                "Content-Type": "application/x-www-form-urlencoded",
                "Accept": "application/vnd.opentimestamps.v1",
                "User-Agent": "BRAID-LATTICE/1.0.0",
            },
            method="POST",
        )
        try:
            with urllib.request.urlopen(req, timeout=15) as resp:
                if resp.status == 200:
                    data = resp.read()
                    if len(data) > 16:
                        responses.append((cal, data))
        except Exception as exc:
            sys.stderr.write(f"OTS calendar {cal} skipped: {exc}\n")

    if not responses:
        return False

    # Standard OpenTimestamps v1 magic header + version 0x01 + SHA256 op 0x08 + 32-byte digest + forks
    magic = b"\x00OpenTimestamps\x00\x00Proof\x00\xbf\x89\xe2\xe8\x84\xe8\x92\x94"
    buf = bytearray(magic)
    buf.append(0x01)  # version 1
    buf.append(0x08)  # SHA256 op
    buf.extend(digest)
    for idx, (_cal, payload) in enumerate(responses):
        if idx < len(responses) - 1:
            buf.append(0xFF)  # fork marker for additional calendar attestation
        buf.extend(payload)
    out_ots.write_bytes(bytes(buf))
    print(f"OpenTimestamps (.ots): PASS ({len(responses)}/3 calendars, {len(buf)} bytes -> {out_ots.name})")
    return True


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify-only", action="store_true")
    args = parser.parse_args()

    data_manifest = ROOT / "data" / "MANIFEST.sha256"
    root_manifest = ROOT / "MANIFEST.sha256"

    if args.verify_only:
        verify_manifest(data_manifest, ROOT / "data")
        verify_manifest(root_manifest, ROOT)
        print("PASS: Both data/MANIFEST.sha256 and MANIFEST.sha256 verified cleanly.")
        return 0

    write_manifest(data_manifest, DATA_FILES, ROOT / "data")
    write_manifest(root_manifest, ROOT_FILES, ROOT)
    verify_manifest(data_manifest, ROOT / "data")
    verify_manifest(root_manifest, ROOT)
    print(f"Wrote data/MANIFEST.sha256 ({len(DATA_FILES)} entries) & MANIFEST.sha256 ({len(ROOT_FILES)} entries).")

    tsr_ok = stamp_rfc3161(root_manifest, ROOT / "MANIFEST.sha256.tsr")
    ots_ok = stamp_opentimestamps(root_manifest, ROOT / "MANIFEST.sha256.ots")
    if not (tsr_ok and ots_ok):
        sys.stderr.write("Warning: one or more external timestamp requests failed.\n")
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
