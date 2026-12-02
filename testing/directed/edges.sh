#!/bin/bash
# edges.sh LIB_A LIB_B [SCRATCH]: edges.c and tables.c on two lib/ trees, with quickproof.conf's flags, and the diff of their output.
# Exit 0: the same.  The trees' seq_t form is found from the text.
set -u
A=$1; B=$2; S=${3:-$(mktemp -d)}; HERE=$(cd "$(dirname "$0")" && pwd); mkdir -p "$S"; cd "$S"
F=(-O1 -g -w -DZSTD_DISABLE_ASM -DDYNAMIC_BMI2=0 -DZSTD_NO_INTRINSICS -DMEM_FORCE_MEMORY_ACCESS=0 -DXXH_FORCE_MEMORY_ACCESS=0 -DXXH_FORCE_ALIGN_CHECK=0 -DZSTD_LEGACY_SUPPORT=0 -DHUF_DISABLE_FAST_DECODE)
if [ ! -f d7 ]; then python3 -c "
import random
random.seed(5)
w=[('w%03d'%i)*random.randint(1,4) for i in range(300)]
import os
os.makedirs('s',exist_ok=True)
for i in range(40): open('s/%d'%i,'w').write(' '.join(random.choice(w) for _ in range(700)))
"; zstd -q -f --train s/* -o d7 --dictID=7 --maxdict=1600; fi
build() { n=$1; L=$2; X=""; grep -q 'const seq_t\* gp_sequence' $L/decompress/zstd_decompress_block.c && X=-DGP_SEQ_PTR; rm -rf o$n; mkdir o$n
  (cd o$n; for f in $L/common/*.c $L/decompress/*.c; do case $f in *zstd_decompress_block.c) ;; *) gcc -c "${F[@]}" '-DGP_DST_NEAR_TOP(dst)=0' -I$L -I$L/common $f 2>/dev/null;; esac; done)
  gcc "${F[@]}" '-DGP_DST_NEAR_TOP(dst)=0' $X -I$L -I$L/common -I$L/decompress "$HERE/edges.c" o$n/*.o -o e.$n -lpthread || exit 2
  gcc -c "${F[@]}" '-DGP_DST_NEAR_TOP(dst)=0' -I$L -I$L/common $L/decompress/zstd_decompress_block.c -o o$n/block.o
  gcc "${F[@]}" -I$L -I$L/common "$HERE/tables.c" o$n/*.o -o t.$n -lpthread || exit 2; }
if [ ! -f e.a ] || [ -n "${REBUILD_A:-}" ]; then build a "$A"; fi
build b "$B"
[ -f a.txt ] || { ./e.a d7 > a.txt; ./t.a >> a.txt; }
./e.b d7 > b.txt; ./t.b >> b.txt
wc -l < a.txt; diff a.txt b.txt | head -${LINES_MAX:-12} | cut -c1-90; cmp -s a.txt b.txt
