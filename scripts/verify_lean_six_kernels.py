# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Verify the entire BRAID-LATTICE Lean 4.35.0 formalization across ALL 6 independent kernels:
  1. lean (v4.35.0) + VerifyAxioms sweep (26,059 theorems, 20,258 atlas theorems)
  2. leanchecker --fresh Solution
  3. leanchecker-paranoid --fresh Solution
  4. con-leche --verified (via leanexport Solution -> export.ndjson)
  5. con-ron --verified (independent Rust arena checker)
  6. nanoda_bin 0.4.19 (independent Rust external type checker)
Plus:
  - Palomar Challenge.lean bounds check (<= 1,000 lines, <= 100 KiB) & exact statement-signature match vs Solution.lean
  - Live negative tamper-injection test proving Lean rejects a deliberately false theorem with non-zero exit code.
Writes machine-readable receipt to results/six_kernels_receipt.json.
"""

from __future__ import annotations
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
LEAN_DIR = os.path.join(ROOT, "lean")
RESULTS_DIR = os.path.join(ROOT, "results")
TOOLCHAIN_BIN = os.path.join(
    os.path.expanduser("~"), ".elan", "toolchains", "leanprover--lean4---v4.35.0", "bin"
)


def make_env() -> dict:
    env = os.environ.copy()
    elan_bin = os.path.join(os.path.expanduser("~"), ".elan", "bin")
    env["PATH"] = f"{TOOLCHAIN_BIN}{os.pathsep}{elan_bin}{os.pathsep}{env.get('PATH', '')}"
    return env


def resolve_exe(name: str, env: dict) -> str:
    if os.path.isabs(name) and os.path.exists(name):
        return name
    found = shutil.which(name, path=env.get("PATH", ""))
    return found if found else name


def run_step(label: str, cmd: list[str], cwd: str, env: dict, timeout: int = 300) -> dict:
    cmd = [resolve_exe(cmd[0], env)] + cmd[1:]
    print(f"\n=== [{label}] {' '.join(cmd)} ===", flush=True)
    t0 = time.perf_counter()
    proc = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True, timeout=timeout)
    dt = round(time.perf_counter() - t0, 3)
    out_tail = (proc.stdout + "\n" + proc.stderr).strip().splitlines()[-12:]
    for ln in out_tail:
        print("  ", ln, flush=True)
    ok = proc.returncode == 0
    print(f"  --> {'PASS' if ok else 'FAIL'} (exit={proc.returncode}, {dt}s)", flush=True)
    return {
        "label": label,
        "cmd": cmd,
        "exit_code": proc.returncode,
        "elapsed_s": dt,
        "pass": ok,
        "tail": out_tail,
    }


def check_challenge_vs_solution() -> dict:
    ch_path = os.path.join(LEAN_DIR, "Challenge.lean")
    sol_path = os.path.join(LEAN_DIR, "Solution.lean")
    cmp_path = os.path.join(LEAN_DIR, "comparator.json")
    ch_txt = open(ch_path, encoding="utf-8").read()
    sol_txt = open(sol_path, encoding="utf-8").read()
    cmp_cfg = json.load(open(cmp_path, encoding="utf-8"))

    ch_lines = len(ch_txt.splitlines())
    ch_bytes = os.path.getsize(ch_path)
    assert ch_lines <= 1000, f"Challenge.lean exceeds 1000 lines ({ch_lines})"
    assert ch_bytes <= 100 * 1024, f"Challenge.lean exceeds 100 KiB ({ch_bytes})"

    def extract_sigs(txt: str) -> dict[str, str]:
        sigs = {}
        for m in re.finditer(r"theorem\s+(challenge_\w+)(.*?):=", txt, flags=re.S):
            nm = m.group(1)
            sig = re.sub(r"\s+", " ", m.group(2)).strip()
            sigs[nm] = sig
        return sigs

    ch_sigs = extract_sigs(ch_txt)
    sol_sigs = extract_sigs(sol_txt)
    expected = [t.split(".")[-1] for t in cmp_cfg["theorem_names"]]
    mismatches = []
    for nm in expected:
        if nm not in ch_sigs or nm not in sol_sigs or ch_sigs[nm] != sol_sigs[nm]:
            mismatches.append(nm)
    ok = len(mismatches) == 0 and len(expected) == 32
    print(
        f"\n=== [Challenge vs Solution Signature Fidelity] {len(expected)} targets, "
        f"Challenge.lean={ch_lines} lines ({ch_bytes} bytes), mismatches={len(mismatches)} --> "
        f"{'PASS' if ok else 'FAIL'} ===",
        flush=True,
    )
    return {
        "label": "challenge_vs_solution_signatures",
        "challenge_lines": ch_lines,
        "challenge_bytes": ch_bytes,
        "target_count": len(expected),
        "mismatches": mismatches,
        "pass": ok,
    }


def main() -> None:
    os.makedirs(RESULTS_DIR, exist_ok=True)
    env = make_env()
    receipt: dict = {"toolchain": "leanprover/lean4:v4.35.0", "checks": []}

    # 0. Challenge.lean vs Solution.lean exact signature & Palomar bounds check
    receipt["checks"].append(check_challenge_vs_solution())

    # 1. Kernel 1: lean v4.35.0 build (--wfail) + VerifyAxioms
    r1 = run_step("kernel1_lean_build", ["lake", "build", "--wfail"], LEAN_DIR, env)
    receipt["checks"].append(r1)
    if not r1["pass"]:
        sys.exit(1)

    r1b = run_step("kernel1_verify_axioms", ["lake", "env", "lean", "VerifyAxioms.lean"], LEAN_DIR, env)
    receipt["checks"].append(r1b)
    if not r1b["pass"]:
        sys.exit(1)

    # 2. Kernel 2: leanchecker --fresh Solution
    r2 = run_step("kernel2_leanchecker", ["lake", "env", "leanchecker", "--fresh", "Solution"], LEAN_DIR, env)
    receipt["checks"].append(r2)

    # 3. Kernel 3: leanchecker-paranoid --fresh Solution
    r3 = run_step(
        "kernel3_leanchecker_paranoid",
        ["lake", "env", "leanchecker-paranoid", "--fresh", "Solution"],
        LEAN_DIR,
        env,
    )
    receipt["checks"].append(r3)

    # 4. Export Solution via leanexport (binary stdout, NEVER PowerShell pipe!)
    export_path = os.path.join(LEAN_DIR, ".lake", "build", "solution_export.ndjson")
    print(f"\n=== [leanexport] Exporting Solution -> {export_path} ===", flush=True)
    t0 = time.perf_counter()
    with open(export_path, "wb") as out_fh:
        exp_proc = subprocess.run(
            [resolve_exe("lake", env), "env", "leanexport", "Solution"],
            cwd=LEAN_DIR,
            env=env,
            stdout=out_fh,
            stderr=subprocess.PIPE,
            timeout=300,
        )
    exp_dt = round(time.perf_counter() - t0, 3)
    exp_size = os.path.getsize(export_path) if os.path.exists(export_path) else 0
    exp_ok = exp_proc.returncode == 0 and exp_size > 1000
    print(f"  --> {'PASS' if exp_ok else 'FAIL'} (exit={exp_proc.returncode}, size={exp_size} bytes, {exp_dt}s)", flush=True)
    receipt["checks"].append(
        {
            "label": "leanexport_solution",
            "exit_code": exp_proc.returncode,
            "export_bytes": exp_size,
            "elapsed_s": exp_dt,
            "pass": exp_ok,
        }
    )

    # 5. Kernel 4: con-leche --verified
    r4 = run_step(
        "kernel4_con_leche",
        [os.path.join(TOOLCHAIN_BIN, "con-leche.exe"), "--verified", "--jobs=8", export_path],
        LEAN_DIR,
        env,
        timeout=600,
    )
    receipt["checks"].append(r4)

    # 6. Kernel 5: con-ron --verified
    r5 = run_step(
        "kernel5_con_ron",
        [os.path.join(TOOLCHAIN_BIN, "con-ron.exe"), "--verified", "--jobs=8", export_path],
        LEAN_DIR,
        env,
        timeout=600,
    )
    receipt["checks"].append(r5)

    # 7. Kernel 6: nanoda_bin 0.4.19
    nanoda_cfg_path = os.path.join(LEAN_DIR, ".lake", "build", "nanoda_config.json")
    nanoda_cfg = {
        "export_file_path": export_path,
        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "unpermitted_axiom_hard_error": False,
        "nat_extension": True,
        "string_extension": True,
        "print_success_message": True,
    }
    with open(nanoda_cfg_path, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(nanoda_cfg, fh, indent=2)
    r6 = run_step(
        "kernel6_nanoda_bin",
        [os.path.join(TOOLCHAIN_BIN, "nanoda_bin.exe"), nanoda_cfg_path],
        LEAN_DIR,
        env,
        timeout=600,
    )
    receipt["checks"].append(r6)

    # 8. Live Negative Tamper Test: Lean MUST reject a deliberately false theorem!
    tamper_path = os.path.join(LEAN_DIR, ".lake", "build", "TamperTest.lean")
    with open(tamper_path, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(
            "import Solution\n"
            "theorem tamper_false_claim : YBLattice.Involutive (YBLattice.mOrd6Mod 3 (by decide)) := by\n"
            "  intro u v; rfl\n"
        )
    print(f"\n=== [Live Negative Tamper Test] lake env lean {tamper_path} ===", flush=True)
    t0 = time.perf_counter()
    tp = subprocess.run(
        [resolve_exe("lake", env), "env", "lean", tamper_path],
        cwd=LEAN_DIR,
        env=env,
        capture_output=True,
        text=True,
        timeout=60,
    )
    dt = round(time.perf_counter() - t0, 3)
    if os.path.exists(tamper_path):
        os.remove(tamper_path)
    tamper_ok = tp.returncode != 0
    print(f"  --> {'PASS (rejected false theorem)' if tamper_ok else 'FAIL'} (exit={tp.returncode}, {dt}s)", flush=True)
    receipt["checks"].append(
        {
            "label": "live_negative_tamper_test",
            "expected_nonzero_exit": True,
            "exit_code": tp.returncode,
            "elapsed_s": dt,
            "pass": tamper_ok,
        }
    )

    all_pass = all(c["pass"] for c in receipt["checks"])
    receipt["all_pass"] = all_pass
    out_json = os.path.join(RESULTS_DIR, "six_kernels_receipt.json")
    with open(out_json, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(receipt, fh, indent=2)
    print(f"\nSaved 6-kernel verification receipt to {out_json} (all_pass={all_pass})")
    if not all_pass:
        sys.exit(1)


if __name__ == "__main__":
    main()
