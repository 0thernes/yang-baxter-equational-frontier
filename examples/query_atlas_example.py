#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Example 2: Query the 144x144 SYBA Equational Implication Atlas manifest."""

from __future__ import annotations

import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def main() -> int:
    manifest = json.loads((ROOT / "data" / "atlas_manifest.json").read_text(encoding="utf-8"))
    laws = {entry["name"]: entry["idx"] for entry in manifest["laws"]}
    rows = manifest["matrix_rows"]

    queries = [
        ("TwoUnitary", "MaxEntangleRect"),
        ("LeftIdemLeftLatin", "LatinQuandle"),
        ("SqFreeTwoUnitary", "TrivialSYBA"),
        ("SelfDualOps", "DiagCommuteR"),
        ("GI_StrongL1", "CrossMedial"),
        ("InvolSqFreeND", "SwapAbsorbLR"),
        ("CubicBraid", "Irretractable"),
    ]
    print(
        f"Atlas summary: {manifest['proved_implications']} proved, "
        f"{manifest['proved_separations']} separated, "
        f"{manifest['open_frontier_pairs']} open ({manifest['closure_percent']}%)"
    )
    for src, dst in queries:
        i, j = laws[src], laws[dst]
        code = rows[i][j]
        if code == "T":
            print(f"  {src} => {dst}: PROVED (Lean theorem: imp_L{i:03d}_L{j:03d})")
        elif code == "F":
            print(f"  {src} =/=> {dst}: SEPARATED (Lean theorem: sep_L{i:03d}_L{j:03d})")
        else:
            print(f"  {src} ?=> {dst}: OPEN FRONTIER")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
