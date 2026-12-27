#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c source.sha256
if grep -nEw 'sorry|admit|native_decide|axiom' Sparse/*.lean; then
  exit 1
else
  test "$?" -eq 1
fi
lake exe cache get
lake build
python3 - <<'PY'
from pathlib import Path
import re
import subprocess
import tempfile

names = re.findall(r"--theorem (Sparse\.[\w.]+)", Path("audit.sh").read_text())
if len(set(names)) != 26:
    raise SystemExit("Expected 26 distinct declarations in audit.sh")
with tempfile.TemporaryDirectory() as work:
    query = Path(work) / "Audit.lean"
    query.write_text("import Sparse.Main\n" + "".join(f"#print axioms {n}\n" for n in names))
    log = subprocess.check_output(["lake", "env", "lean", str(query)], text=True)
print(log)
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
