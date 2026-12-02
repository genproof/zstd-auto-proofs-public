#!/bin/bash
# inplace.sh LIB_A LIB_B [SCRATCH]: inplace.c built on two lib/ trees with quickproof.conf's flags, and the diff of their output.
# Exit 0: the same on every offset.  LIB_B's unit is built by clang as well; no sanitizer, since src and dst overlap on purpose.
set -u
A=$1; B=$2; S=${3:-$(mktemp -d)}; HERE=$(cd "$(dirname "$0")" && pwd); mkdir -p "$S"; cd "$S"
python3 - <<'E'
import random
random.seed(11)
w=[('w%02d'%i)*random.randint(1,3) for i in range(60)]
for n,k in (('c1',40),('c2',300),('c3',2500)):
    open(n,'w').write(' '.join(random.choice(w) for _ in range(k)))
E
for c in c1 c2 c3; do [ -f $c.zst ] || zstd -q -19 -f --no-check -c $c > $c.zst; done
F=(-O1 -g -w -DZSTD_DISABLE_ASM -DDYNAMIC_BMI2=0 -DZSTD_NO_INTRINSICS -DMEM_FORCE_MEMORY_ACCESS=0 -DXXH_FORCE_MEMORY_ACCESS=0 -DXXH_FORCE_ALIGN_CHECK=0 -DZSTD_LEGACY_SUPPORT=0 -DHUF_DISABLE_FAST_DECODE)
build() { n=$1; L=$2; rm -rf o$n; mkdir o$n; (cd o$n; for f in $L/common/*.c $L/decompress/*.c; do gcc -c "${F[@]}" '-DGP_DST_NEAR_TOP(dst)=0' -I$L -I$L/common $f 2>/dev/null; done); gcc "${F[@]}" -I$L "$HERE/inplace.c" o$n/*.o -o ip.$n -lpthread; }
build a "$A"; build b "$B"
./ip.a c1 c1.zst c2 c2.zst c3 c3.zst > a.txt; ./ip.b c1 c1.zst c2 c2.zst c3 c3.zst > b.txt
wc -l < a.txt; diff a.txt b.txt | head -${LINES_MAX:-12}; cmp -s a.txt b.txt
