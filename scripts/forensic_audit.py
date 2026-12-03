#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Forensic full-repository audit across every tracked directory, file, line, token, syntax,
and cross-document quantitative consistency (Hardening Cycles 1-3).
"""

from __future__ import annotations

import ast
import json
import os
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

IGNORE_DIRS = {
    ".git",
    ".lake",
    "target",
    "build",
    "__pycache__",
    ".zig-cache",
    "zig-out",
    "node_modules",
    ".venv",
    "venv",
}

TEXT_EXTS = {
    ".lean", ".py", ".c", ".cpp", ".h", ".asm", ".rs", ".zig", ".esk", ".mjs",
    ".sh", ".ps1", ".tla", ".cfg", ".tex", ".bib", ".md", ".txt", ".json",
    ".yaml", ".yml", ".toml", ".tsv", ".html", ".mdc", ".cff", ".example",
}

SPDX_REQUIRED_EXTS = {
    ".lean", ".py", ".c", ".cpp", ".asm", ".rs", ".zig", ".esk", ".mjs",
    ".sh", ".tla", ".tex", ".yml", ".html",
}


def strip_lean_comments(text: str) -> list[tuple[int, str]]:
    """Return (1-based line_no, code_only_text) with Lean /- ... -/ and -- comments stripped."""
    out: list[tuple[int, str]] = []
    depth = 0
    for lineno, line in enumerate(text.splitlines(), 1):
        i = 0
        n = len(line)
        buf: list[str] = []
        while i < n:
            if depth == 0 and line[i : i + 2] == "--":
                break
            if line[i : i + 2] == "/-":
                depth += 1
                i += 2
                continue
            if depth > 0 and line[i : i + 2] == "-/":
                depth -= 1
                i += 2
                continue
            if depth == 0:
                buf.append(line[i])
            i += 1
        out.append((lineno, "".join(buf)))
    return out


def iter_repo_files() -> list[Path]:
    out: list[Path] = []
    for dirpath, dirnames, filenames in os.walk(ROOT):
        dirnames[:] = sorted(d for d in dirnames if d not in IGNORE_DIRS)
        for fn in sorted(filenames):
            p = Path(dirpath) / fn
            rel = p.relative_to(ROOT).as_posix()
            if rel.startswith("third_party/moonlab/"):
                continue
            if p.suffix.lower() in {".exe", ".o", ".obj", ".pdb", ".ndjson", ".olean", ".ilean"}:
                continue
            out.append(p)
    return out


def check_cross_doc_consistency(findings: list[tuple[str, str, str]]) -> None:
    """Verify key headline numbers match identically across manifests, receipts, paper, README, and docs."""
    atlas = json.loads((ROOT / "data" / "atlas_manifest.json").read_text(encoding="utf-8"))
    bench = json.loads((ROOT / "results" / "benchmark_stats.json").read_text(encoding="utf-8"))
    cites = json.loads((ROOT / "results" / "citation_audit.json").read_text(encoding="utf-8"))
    axioms_txt = (ROOT / "results" / "axioms_report.txt").read_text(encoding="utf-8")

    assert "checkedTotal=26059" in axioms_txt
    assert "zeroAxiomTheorems=4403" in axioms_txt
    assert atlas["proved_implications"] == 1845
    assert atlas["proved_separations"] == 18413
    assert atlas["open_frontier_pairs"] == 334
    assert bench["treatment"]["total_hits"] == 139
    assert cites["passed"] == 21

    checks = [
        ("README.md", ["26,059", "20,258", "1,845", "18,413", "334", "4,403", "77", "98.38%"]),
        ("paper/main.tex", ["26{,}059", "20{,}258", "1{,}845", "18{,}413", "334", "4{,}403", "77", "98.38", "139", "4.633", "2.588"]),
        ("CLAIMS.md", ["20,258", "1,845", "18,413", "334", "139", "400", "81"]),
        ("LIMITATIONS.md", ["26,059", "4,403", "334", "98.38", "B44"]),
        ("site/index.html", ["26,059", "20,258", "1,845", "18,413", "334", "4,403"]),
    ]
    for rel, tokens in checks:
        p = ROOT / rel
        if not p.exists():
            findings.append(("gap", rel, "Expected core document missing"))
            continue
        txt = p.read_text(encoding="utf-8")
        for tok in tokens:
            if tok not in txt:
                findings.append(("conflict", rel, f"Missing expected canonical metric token: {tok!r}"))


def main() -> int:
    files = iter_repo_files()
    findings: list[tuple[str, str, str]] = []
    total_lines = 0

    for p in files:
        rel = p.relative_to(ROOT).as_posix()
        size = p.stat().st_size
        if size > 5 * 1024 * 1024:
            findings.append(("concern", rel, f"File exceeds 5 MiB ({size} B)"))

        if p.suffix.lower() not in TEXT_EXTS and p.name not in {
            "justfile", "VERSION", "LICENSE", "LICENSE-DOCS", ".gitignore",
            ".gitattributes", ".editorconfig", "MANIFEST.sha256",
        }:
            continue

        try:
            text = p.read_bytes().decode("utf-8")
        except UnicodeDecodeError as exc:
            findings.append(("error", rel, f"Non-UTF-8 encoding: {exc}"))
            continue

        lines = text.splitlines()
        total_lines += len(lines)

        # 1. Legal/Identity hygiene: zero occurrences of forbidden LLC string
        for idx, line in enumerate(lines, 1):
            if "0thernes LLC" in line and rel not in {"AGENTS.md", "tests/test_all.py", "scripts/forensic_audit.py", "HARDENING_LOG.md"}:
                findings.append(("conflict", f"{rel}:{idx}", "Forbidden affiliation string '0thernes LLC'"))

        # 2. Stale draft dates, inaccurate runtime version, or overclaimed zero Classical.choice
        for idx, line in enumerate(lines, 1):
            if "April 17, 2026" in line or "2026-04-17" in line:
                if rel not in {"HARDENING_LOG.md", "scripts/forensic_audit.py", "docs/reviews/2026-12-03-redteam-audit.md"}:
                    findings.append(("conflict", f"{rel}:{idx}", "Stale draft date instead of 2026-12-03"))
            if "Python 3.13" in line and rel not in {"HARDENING_LOG.md", "scripts/forensic_audit.py"}:
                findings.append(("conflict", f"{rel}:{idx}", "Claims Python 3.13 instead of Python 3.9+"))
            if re.search(r"zero\s+Classical\.choice", line, flags=re.IGNORECASE):
                if rel not in {"HARDENING_LOG.md", "scripts/forensic_audit.py"}:
                    findings.append(("conflict", f"{rel}:{idx}", "Overclaim 'zero Classical.choice' contradicts VerifyAxioms.lean"))

        # 3. SPDX header check on source files
        if p.suffix.lower() in SPDX_REQUIRED_EXTS and not rel.startswith("lean/YBLattice/Shards/"):
            head = "\n".join(lines[:10])
            if "SPDX-License-Identifier:" not in head:
                findings.append(("gap", rel, "Missing SPDX-License-Identifier header"))

        # 4. Forbidden Lean tokens in active Lean code (with comments properly stripped)
        if p.suffix == ".lean" and rel.startswith("lean/") and rel not in {"lean/Challenge.lean", "lean/VerifyAxioms.lean"}:
            for idx, code in strip_lean_comments(text):
                if re.search(r"\b(sorry|admit|native_decide)\b", code):
                    findings.append(("hole", f"{rel}:{idx}", f"Forbidden Lean code token: {code.strip()[:80]}"))
                if re.match(r"^\s*axiom\s+", code):
                    findings.append(("hole", f"{rel}:{idx}", f"Custom axiom declaration: {code.strip()[:80]}"))

        # 5. Python AST syntax check
        if p.suffix == ".py":
            try:
                ast.parse(text, filename=rel)
            except SyntaxError as exc:
                findings.append(("bug", f"{rel}:{exc.lineno}", f"Python syntax error: {exc.msg}"))

        # 6. JSON validity check
        if p.suffix == ".json":
            try:
                json.loads(text)
            except json.JSONDecodeError as exc:
                findings.append(("bug", f"{rel}:{exc.lineno}", f"Invalid JSON: {exc.msg}"))

        # 7. Markdown relative link integrity check
        if p.suffix == ".md":
            for idx, line in enumerate(lines, 1):
                for m in re.finditer(r"\[[^\]]+\]\(([^)#\s]+)\)", line):
                    target = m.group(1)
                    if target.startswith(("http://", "https://", "mailto:", "file://", "#")):
                        continue
                    if "*" in target or target.endswith(".."):
                        continue
                    resolved = (p.parent / target).resolve()
                    if not resolved.exists():
                        findings.append(("issue", f"{rel}:{idx}", f"Broken relative link: {target}"))

        # 8. Unresolved template placeholders
        if rel not in {"scripts/Audit-Repo.ps1", "scripts/forensic_audit.py", "HARDENING_LOG.md"}:
            if re.search(r"\{\{(PROJECT_NAME|DESCRIPTION|OWNER|YEAR|DATE)\}\}|TODO\(fill\)", text):
                findings.append(("gap", rel, "Unresolved template placeholder"))

    check_cross_doc_consistency(findings)

    print(f"Forensic audit scanned {len(files)} files ({total_lines:,} lines). Findings: {len(findings)}")
    for cls, loc, detail in findings:
        print(f"  [{cls.upper():9}] {loc} — {detail}")
    return 1 if findings else 0


if __name__ == "__main__":
    raise SystemExit(main())
