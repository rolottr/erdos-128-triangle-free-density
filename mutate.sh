#!/bin/sh
set -eu
cd "$(dirname "$0")"
tempdir=$(mktemp -d)
trap 'rm -rf "$tempdir"' EXIT
sed 's/8 \* Fintype.card V \^ 2 < 75/9 * Fintype.card V ^ 2 < 75/' Sparse/Cuts.lean > "$tempdir/Mutation.lean"
diff -u Sparse/Cuts.lean "$tempdir/Mutation.lean" || test $? = 1
if lake env lean "$tempdir/Mutation.lean" > "$tempdir/log" 2>&1; then
  echo "unexpected acceptance"
  exit 1
fi
cat "$tempdir/log"
grep -q 'mod_cast has type' "$tempdir/log"
grep -q '9 \* Fintype.card V' "$tempdir/log"
echo 'Mutation rejected as expected'
