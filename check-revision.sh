#!/usr/bin/env bash
# Use the public base project and the new consistency proof.
set -euo pipefail
cd "$(dirname "$0")"
unset LEAN_PATH
if [[ ! -f .lake/build/lib/lean/checks/Numbered.olean ]]; then
  bash verify-lean.sh
fi
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Analysis/Distribution/SchwartzSpace/Deriv.olean ]]; then
  lake exe cache get Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
fi
mkdir -p .lake/verification
log=.lake/verification/RevisedConsistency.txt
lake env lean -DwarningAsError=true -s65536 \
  -o .lake/build/lib/lean/RevisedConsistency.olean RevisedConsistency.lean | tee "$log"
test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$log")" = 17
lake env leanchecker -v RevisedConsistency | tee .lake/verification/RevisedConsistency-replay.txt
grep -Fxq 'replaying RevisedConsistency' .lake/verification/RevisedConsistency-replay.txt
echo 'REVISED CONSISTENCY CHECK PASSED'
