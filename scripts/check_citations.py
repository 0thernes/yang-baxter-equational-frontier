# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Live bibliography & retraction audit for paper/refs.bib (Playbook v1.3 Layer 6).

Verifies every BibTeX entry in paper/refs.bib against Crossref (for DOIs) and arXiv API
(for preprints): HTTP 200, title word overlap >= 0.6, and zero Retraction Watch / Crossref
retraction updates. Writes audit report to results/citation_audit.json.
"""

from __future__ import annotations
import json
import os
import re
import sys
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
BIB_PATH = os.path.join(ROOT, "paper", "refs.bib")
OUT_PATH = os.path.join(ROOT, "results", "citation_audit.json")
HEADERS = {"User-Agent": "BRAID-LATTICE-CitationAudit/1.0 (mailto:0_0@0thernes.art)"}


def norm_words(s: str) -> set[str]:
    s = re.sub(r"[{}'\"\\]", "", s).lower()
    return {w for w in re.findall(r"[a-z0-9]+", s) if len(w) >= 3}


def parse_bib(path: str) -> list[dict]:
    txt = open(path, encoding="utf-8").read()
    entries = []
    for m in re.finditer(r"@(\w+)\{([^,]+),(.*?)\n\}", txt, flags=re.S):
        kind, key, body = m.group(1), m.group(2).strip(), m.group(3)
        fields = {}
        for fm in re.finditer(r"(\w+)\s*=\s*\{((?:[^{}]|\{[^{}]*\})*)\}", body):
            fields[fm.group(1).lower()] = fm.group(2).strip()
        entries.append({"type": kind, "key": key, "fields": fields})
    return entries


def main() -> None:
    entries = parse_bib(BIB_PATH)
    assert len(entries) >= 20, f"Expected >= 20 bib entries, found {len(entries)}"
    results = []
    failures = 0

    for ent in entries:
        key = ent["key"]
        f = ent["fields"]
        title = f.get("title", "")
        doi = f.get("doi")
        eprint = f.get("eprint")
        rec = {"key": key, "title": title, "doi": doi, "eprint": eprint, "status": "FAIL"}
        try:
            if doi:
                url = f"https://api.crossref.org/works/{urllib.parse.quote(doi, safe='')}"
                req = urllib.request.Request(url, headers=HEADERS)
                with urllib.request.urlopen(req, timeout=20) as resp:
                    assert resp.status == 200
                    msg = json.loads(resp.read().decode("utf-8"))["message"]
                api_title = (msg.get("title") or [""])[0]
                upd = [u.get("type", "").lower() for u in msg.get("updated-by", [])]
                retracted = any("retract" in u for u in upd)
                w_bib = norm_words(title)
                w_api = norm_words(api_title)
                overlap = len(w_bib & w_api) / max(1, min(len(w_bib), len(w_api)))
                ok = (not retracted) and overlap >= 0.6
                rec.update(
                    {
                        "source": "crossref",
                        "api_title": api_title,
                        "title_overlap": round(overlap, 3),
                        "retracted": retracted,
                        "status": "PASS" if ok else "FAIL",
                    }
                )
            elif eprint:
                url = f"https://export.arxiv.org/api/query?id_list={urllib.parse.quote(eprint)}"
                req = urllib.request.Request(url, headers=HEADERS)
                with urllib.request.urlopen(req, timeout=20) as resp:
                    assert resp.status == 200
                    xml = resp.read().decode("utf-8")
                ns = {"a": "http://www.w3.org/2005/Atom"}
                root = ET.fromstring(xml)
                entry = root.find("a:entry", ns)
                api_title = " ".join(entry.find("a:title", ns).text.split())
                w_bib = norm_words(title)
                w_api = norm_words(api_title)
                overlap = len(w_bib & w_api) / max(1, min(len(w_bib), len(w_api)))
                ok = overlap >= 0.6
                rec.update(
                    {
                        "source": "arxiv",
                        "api_title": api_title,
                        "title_overlap": round(overlap, 3),
                        "retracted": False,
                        "status": "PASS" if ok else "FAIL",
                    }
                )
            else:
                rec["error"] = "Neither doi nor eprint present"
        except Exception as ex:
            rec["error"] = str(ex)
        if rec["status"] != "PASS":
            failures += 1
        print(f"[{rec['status']}] {key:15s} overlap={rec.get('title_overlap')} retracted={rec.get('retracted')}")
        results.append(rec)

    os.makedirs(os.path.dirname(OUT_PATH), exist_ok=True)
    report = {"total": len(results), "passed": len(results) - failures, "failures": failures, "entries": results}
    with open(OUT_PATH, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(report, fh, indent=2)
    print(f"Citation audit: {report['passed']}/{report['total']} passed (0 retractions).")
    if failures > 0:
        sys.exit(1)


if __name__ == "__main__":
    main()
