#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
sha256sum -c source.sha256
if grep -nEw 'sorry|admit|native_decide|axiom' Sparse/*.lean Sparse/Campaign28/*.lean Audit.lean; then
  exit 1
else
  test "$?" -eq 1
fi
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic.olean ]]; then
  lake exe cache get
fi
lake build
python3 - <<'PY'
from pathlib import Path
import re
import subprocess
import tempfile

names = re.findall(r"--theorem (Sparse\.[\w.]+)", Path("audit.sh").read_text())
if len(set(names)) != 26:
    raise SystemExit("Expected 26 distinct declarations in audit.sh")
audit = Path("Audit.lean").read_text()
campaign = re.findall(r"#print axioms (SparseHalf\.[\w.]+)", audit)
if len(set(campaign)) != 37:
    raise SystemExit("Expected 37 distinct campaign declarations in Audit.lean")
with tempfile.TemporaryDirectory() as work:
    query = Path(work) / "Audit.lean"
    query.write_text(audit + "\n" + "".join(f"#print axioms {n}\n" for n in names))
    result = subprocess.run(["lake", "env", "lean", str(query)], text=True, stdout=subprocess.PIPE)
    log = result.stdout
print(log)
result.check_returncode()
names.extend(campaign)
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name in names:
    match = re.search(rf"'{re.escape(name)}' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", log)
    if not match:
        raise SystemExit(f"Missing audit output for {name}")
    axioms = {s.strip() for s in (match[1] or "").split(",") if s.strip()}
    if axioms - allowed:
        raise SystemExit(f"Unexpected axioms for {name}: {axioms - allowed}")
print(f"Standard axiom check passed for {len(names)} declarations")
PY
python3 verify.py
python3 verify.py --self-test --control
expect_violation() {
  local marker=$1 status=0 fault
  shift
  fault=$(python3 verify.py --self-test "$@" 2>&1) || status=$?
  test "$status" = 10
  printf '%s\n' "$fault" | grep -F "$marker"
}
expect_violation 'VIOLATION:'
expect_violation 'VIOLATION: envelope 0 coefficient (0,0) = -' --polynomial
python3 verify_packets.py
