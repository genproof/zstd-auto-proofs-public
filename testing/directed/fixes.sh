#!/bin/bash
# fixcheck.sh UPSTREAM_LIB PATCHED_LIB [SCRATCH]: what the two fuzz lanes cannot reach, run directly against both builds:
#   f4.c    F4: a set of DDicts, two frames, the second one with no DDict in the set (a stop hides this from the harness)
#   f578.c  F5: skippable frames of 2^32 - 8 bytes or more (4 GiB of address space, one page touched), F7: a frame with more
#           content than it declares, F8: oversizedDuration on a heap and a static context
# Prints each build's results, then their diff.  Needs gcc with ASan and the zstd command, for the dictionaries.
set -u
A=$1; B=$2; S=${3:-$(mktemp -d)}; HERE=$(cd "$(dirname "$0")" && pwd); mkdir -p "$S/s"; cd "$S"
python3 - <<'E'
import random
random.seed(7)
w=[('w%03d'%i)*random.randint(1,4) for i in range(400)]
for i in range(60): open('s/%d'%i,'w').write(' '.join(random.choice(w) for _ in range(900)))
open('p1','w').write(' '.join(random.choice(w) for _ in range(800)))
open('p2','w').write(' '.join(random.choice(w) for _ in range(800)))
E
zstd -q -f --train s/* -o d7 --dictID=7 --maxdict=8000; zstd -q -f --train s/1* s/2* -o d8 --dictID=8 --maxdict=7000; zstd -q -f --train s/3* s/4* -o d9 --dictID=9 --maxdict=7000
zstd -q -f -c -D d7 p1 > f7; zstd -q -f -c -D d8 --no-dictID p2 > f8n; zstd -q -f -c -D d9 --no-dictID p2 > f9n
build() { n=$1; L=$2; rm -rf o$n; mkdir o$n; (cd o$n; for f in $L/common/*.c $L/decompress/*.c; do gcc -c -O1 -g -fsanitize=address -DZSTD_DISABLE_ASM -DZSTD_LEGACY_SUPPORT=0 -I$L -I$L/common $f 2>/dev/null; done)
  for t in f4 f578; do gcc -w -O1 -g -fsanitize=address -I$L "$HERE/$t.c" o$n/*.o -o $t.$n -lpthread; done; }
run() { n=$1; export ASAN_OPTIONS=detect_leaks=0
  for m in 0 1 2; do ./f4.$n $m 2>&1 | grep -E '^mode|AddressSanitizer: |#0 .* in ZSTD' | head -2 | sed 's/ \/.*//; s/==[0-9]*==ERROR: AddressSanitizer: //; s/ on address.*//; s/#0 0x[0-9a-f]* in //'; done
  ./f578.$n 2>&1; }
build up "$A"; build pa "$B"; run up > up.txt; run pa > pa.txt; cat pa.txt; echo "---- first tree to second"; diff up.txt pa.txt
