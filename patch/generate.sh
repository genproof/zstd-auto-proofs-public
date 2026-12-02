#!/bin/bash
# generate.sh UPSTREAM [OUT]: runs this branch's patch scripts on the lib/ of a zstd checkout at 01b7154f1172, in OUT (by
# default a temporary directory), and checks that every file of this branch's lib/ is their output.
set -euo pipefail
UP=$(cd "$1" && pwd); HERE=$(cd "$(dirname "$0")" && pwd); REPO=$(dirname "$HERE"); OUT=${2:-$(mktemp -d)}
mkdir -p "$OUT"; rm -rf "${OUT:?}/lib"; cp -r "$UP/lib" "$OUT/lib"; cd "$OUT"
for s in zstdpatch vstpatch lawhooks asserts fixes proofneeds; do python3 "$HERE/$s.py"; done
cd "$REPO"; bad=0
for f in $(git ls-files lib); do cmp -s "$f" "$OUT/$f" || { echo "differs: $f"; bad=1; }; done
[ $bad = 0 ] && echo "lib/ is the output of the patch scripts"
exit $bad
