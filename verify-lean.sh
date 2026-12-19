#!/usr/bin/env bash
# Lean verification without the manuscript. Keep verify.sh for the original TeX audit.
set -euo pipefail
cd "$(dirname "$0")"
unset LEAN_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
export PYTHONDONTWRITEBYTECODE=1
mode=${1:---build}
usage() {
  echo "Usage: bash verify-lean.sh [--build|--sources|--audit|--step3]"
  echo "  --build    Build from source, audit the proofs and check Step 3 (default)"
  echo "  --sources  Check the base release hashes and import order with Python only"
  echo "  --audit    Re-run the audits and Step 3 using an existing build"
  echo "  --step3    Re-check just the revised proof using an existing build"
}
if (( $# > 1 )); then usage >&2; exit 2; fi
case "$mode" in
  -h|--help) usage; exit ;;
  --sources|--build|--audit|--step3) ;;
  *) usage >&2; exit 2 ;;
esac

if [[ "$mode" == --sources ]]; then
  python3 - <<'PY'
from pathlib import Path
import sys
sys.path.insert(0, "checks")
import scan
files, _ = scan.inventory()
scan.independent_modules()
scan.proof_source(Path("AlphaStableStep3.lean"))
expected = {str(p.relative_to(scan.ROOT)) for p in files}
expected.update(str(p) for ext in ("*.lean","*.py") for p in Path("checks").glob(ext))
expected.update(["verify.sh", "lake-manifest.json", "lakefile.toml", "lean-toolchain"])
for line in Path("sources.sha256").read_text().splitlines():
    digest, name = line.split("  ", 1)
    if name in (scan.TEX, scan.CORRECTED):
        continue
    scan.need(name in expected and scan.digest(name) == digest, f"Unexpected or changed file: {name}")
    expected.remove(name)
scan.need(not expected, f"Missing from manifest: {expected}")
print("Base release code matches sources.sha256. TeX inputs excluded.")
PY
  exit
fi

log=.lake/verification
lib=.lake/build/lib/lean
mkdir -p "$log" "$lib/checks"
flags=(-DwarningAsError=true -s65536)
lean --version | tee "$log/lean.txt"
grep -q 'version 4\.37\.0,' "$log/lean.txt"
if [[ "$mode" == --build ]]; then
  # Download only the transitive dependencies of mathlib imports used here.
  python3 - <<'PY' > "$log/mathlib-imports.txt"
from pathlib import Path
import re
files = [p for root in ("StableHeat", "checks") for p in Path(root).rglob("*.lean")]
imports = {n for p in files for n in re.findall(r"^import (Mathlib\.[\w.]+)$", p.read_text(encoding="utf8"), re.M)}
if not imports:
    raise SystemExit("No mathlib imports found")
print(*sorted(imports), sep="\n")
PY
  deps=()
  missing=false
  while read -r mod; do
    deps+=("$mod")
    if [[ ! -f ".lake/packages/mathlib/.lake/build/lib/lean/${mod//./\/}.olean" ]]; then
      missing=true
    fi
  done < "$log/mathlib-imports.txt"
  if [[ "$missing" == true ]]; then lake exe cache get "${deps[@]}"; fi
  lake --wfail build | tee "$log/build.txt"
  lake env python3 checks/compile_supplements.py
elif [[ ! -f "$lib/checks/SameDataLower.olean" ]]; then
  echo "Build the proofs first with: bash verify-lean.sh" >&2
  exit 1
fi

if [[ "$mode" != --step3 ]]; then
  for name in Statements FormulaSignatures Displays Inline Audit; do
    echo "Checking checks/$name.lean"
    lake env lean "${flags[@]}" "checks/$name.lean" > "$log/$name.txt" || {
      tail -n 40 "$log/$name.txt" >&2
      exit 1
    }
  done
  for message in 'AXIOM AUDIT PASSED' 'Proof types checked against independent targets = 94' \
                 'CORRECTION UNDER IDENTICAL HYPOTHESES PASSED' 'KERNEL DEPENDENCY GRAPH EXPORTED'; do
    grep -Fx "$message" "$log/Audit.txt"
  done
fi

lake env lean "${flags[@]}" -o "$lib/AlphaStableStep3.olean" AlphaStableStep3.lean \
  | tee "$log/AlphaStableStep3.txt"
lake env leanchecker -v AlphaStableStep3 | tee "$log/AlphaStableStep3-replay.txt"
echo "Lean checks passed ($mode)"

