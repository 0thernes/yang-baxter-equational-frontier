#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Compile the AMS-LaTeX manuscript, verify zero warnings, and build clean-room dist/ artifacts."""

from __future__ import annotations

import os
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PAPER = ROOT / "paper"
DIST = ROOT / "dist"


def run_tectonic(cwd: Path, outdir: Path | None = None) -> None:
    cmd = ["tectonic", "-X", "compile", "main.tex", "--keep-intermediates", "--keep-logs"]
    if outdir is not None:
        cmd.extend(["--outdir", str(outdir)])
    res = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, check=False)
    if res.returncode != 0:
        sys.stderr.write(res.stdout + "\n" + res.stderr + "\n")
        raise RuntimeError(f"Tectonic failed with exit code {res.returncode}")


def check_log(log_path: Path) -> None:
    log = log_path.read_text(encoding="utf-8", errors="replace")
    over = re.findall(r"Overfull \\hbox \(([0-9.]+)pt too wide\)", log)
    under_h = re.findall(r"Underfull \\hbox", log)
    under_v = re.findall(r"Underfull \\vbox", log)
    undef = re.findall(r"(?:Reference|Citation) .* undefined", log)
    miss = re.findall(r"Missing character.*", log)
    if over or under_h or under_v or undef or miss:
        raise RuntimeError(
            f"LaTeX log check failed: overfull={len(over)}, under_h={len(under_h)}, "
            f"under_v={len(under_v)}, undef={len(undef)}, missing={len(miss)}"
        )


def main() -> int:
    build_dir = PAPER / "build"
    build_dir.mkdir(parents=True, exist_ok=True)
    run_tectonic(PAPER, outdir=build_dir)
    check_log(build_dir / "main.log")

    DIST.mkdir(parents=True, exist_ok=True)
    frozen_pdf = DIST / "Donahue_2026_yang_baxter_equational_frontier.pdf"
    shutil.copy2(build_dir / "main.pdf", frozen_pdf)

    tar_path = DIST / "arxiv_submission.tar.gz"
    with tarfile.open(tar_path, "w:gz") as tf:
        tf.add(PAPER / "main.tex", arcname="main.tex")
        tf.add(build_dir / "main.bbl", arcname="main.bbl")
        tf.add(PAPER / "refs.bib", arcname="refs.bib")
        for fig in sorted((PAPER / "figures").glob("*.pdf")):
            tf.add(fig, arcname=f"figures/{fig.name}")

    # Clean-room tarball verification
    with tempfile.TemporaryDirectory() as tmp:
        tmp_path = Path(tmp)
        with tarfile.open(tar_path, "r:gz") as tf:
            tf.extractall(tmp_path)
        run_tectonic(tmp_path)
        check_log(tmp_path / "main.log")
        clean_pdf = tmp_path / "main.pdf"
        if not clean_pdf.exists() or clean_pdf.stat().st_size < 100_000:
            raise RuntimeError("Clean-room compiled PDF missing or unexpectedly small")

    print(
        f"PASS: {frozen_pdf.name} ({frozen_pdf.stat().st_size} B) & "
        f"{tar_path.name} ({tar_path.stat().st_size} B) — 0 overfull, 0 underfull, "
        "0 undefined refs/cites, clean-room arXiv compile PASS."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
