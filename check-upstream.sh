#!/bin/sh
set -eu
cd "$(dirname "$0")"
file=$(mktemp)
trap 'rm -f "$file"' EXIT
curl -fsSL 'https://raw.githubusercontent.com/google-deepmind/formal-conjectures/862ce93ad35062e515912f8820e133ef61d8398c/FormalConjectures/ErdosProblems/128.lean' -o "$file"
python3 - "$file" <<'PY'
from hashlib import sha256
from pathlib import Path
import sys
upstream = Path(sys.argv[1]).read_bytes()
if sha256(upstream).hexdigest() != '96a2720ade01d6dcd158633dbbe3ae34e176f4be9c93044d7d90ab833a589464':
    raise SystemExit('Upstream file hash mismatch')
expected = upstream.decode().split('theorem erdos_128 :\n', 1)[1].split(' := by', 1)[0]
actual = Path('Sparse/Main.lean').read_text().split('def Upstream128 : Prop :=\n', 1)[1].split('\n\n', 1)[0]
if expected != actual:
    raise SystemExit('Proposition differs')
print('Pinned file SHA-256 and exact proposition text match')
PY
