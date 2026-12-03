#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Verify that README.md reproduces the exact verbatim #print axioms output from results/axioms_report.txt."""

from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
README = ROOT / "README.md"
AXIOMS = ROOT / "results" / "axioms_report.txt"


def main() -> int:
    if not README.exists() or not AXIOMS.exists():
        sys.stderr.write("Missing README.md or results/axioms_report.txt\n")
        return 1
    readme_txt = README.read_text(encoding="utf-8").replace("\r\n", "\n")
    axioms_txt = AXIOMS.read_text(encoding="utf-8").replace("\r\n", "\n").strip()

    m = re.search(
        r"<!-- BEGIN_AXIOMS_VERBATIM -->\s*```text\n(.*?)\n```\s*<!-- END_AXIOMS_VERBATIM -->",
        readme_txt,
        flags=re.DOTALL,
    )
    if not m:
        sys.stderr.write("README.md is missing BEGIN_AXIOMS_VERBATIM / END_AXIOMS_VERBATIM fenced block\n")
        return 1

    embedded = m.group(1).strip()
    if embedded != axioms_txt:
        sys.stderr.write("MISMATCH: README.md #print axioms block differs from results/axioms_report.txt\n")
        return 1

    print(f"PASS: README.md verbatim axioms block matches results/axioms_report.txt ({len(axioms_txt.splitlines())} lines).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
