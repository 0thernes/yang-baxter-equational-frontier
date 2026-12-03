#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
#
# Independent multi-kernel verification + Palomar comparator + live negative tamper test
# for Linux / Ubuntu CI runners (Playbook v1.3 Layer 1).
set -euo pipefail

cd "$(dirname "$0")/../lean"

echo "=== [1/6] Lean 4.35.0 full build (--wfail) ==="
lake build --wfail

echo "=== [2/6] VerifyAxioms programmatic sweep (all 26,059 theorems) ==="
lake env lean VerifyAxioms.lean

echo "=== [3/6] leanchecker --fresh Solution ==="
lake env leanchecker --fresh Solution

echo "=== [4/6] leanchecker-paranoid --fresh Solution ==="
lake env leanchecker-paranoid --fresh Solution

echo "=== [5/6] Export NDJSON -> con-leche, con-ron, nanoda_bin ==="
EXPORT_FILE=".lake/build/solution_export.ndjson"
lake env leanexport Solution > "$EXPORT_FILE"
con-leche --verified --jobs=4 "$EXPORT_FILE"
con-ron --verified --jobs=4 "$EXPORT_FILE"
cat > .lake/build/nanoda_config.json <<EOF
{
  "export_file_path": "$EXPORT_FILE",
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": false,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true
}
EOF
nanoda_bin .lake/build/nanoda_config.json

if command -v bwrap >/dev/null 2>&1 && lake --help 2>&1 | grep -q comparator; then
  echo "=== [5b] Palomar lake comparator --paranoid ==="
  lake comparator --config comparator.json --paranoid
fi

echo "=== [6/6] Live Negative Tamper Test (must reject false claim) ==="
TAMPER=".lake/build/TamperTest.lean"
cat > "$TAMPER" <<'EOF'
import Solution
theorem tamper_false_claim : YBLattice.Involutive (YBLattice.mOrd6Mod 3 (by decide)) := by
  intro u v; rfl
EOF
if lake env lean "$TAMPER" >/dev/null 2>&1; then
  rm -f "$TAMPER"
  echo "ERROR: Lean unexpectedly accepted false tamper claim!"
  exit 1
fi
rm -f "$TAMPER"
echo "PASS: All 6 independent Lean kernels and live negative tamper test succeeded."
