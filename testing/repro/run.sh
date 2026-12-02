#!/bin/bash
# run.sh TREE [CFLAGS...]: build TREE's decoder and run the reproducers
set -e
W=${WORK_DIR}; T=$1; shift
O=$(mktemp -d -p $W/b); trap 'rm -r "$O"' EXIT
for f in $T/lib/common/*.c $T/lib/decompress/*.c; do gcc -O1 -w -c -I$T/lib -I$T/lib/common "$@" "$f" -o $O/$(basename $f).o & done
[ "${NOASM:-}" ] || gcc -c "$@" $T/lib/decompress/huf_decompress_amd64.S -o $O/a.o
wait
gcc -O1 -w -I$T/lib $W/tools/repro/repro.c $O/*.o -Wl,--wrap=malloc,--wrap=calloc,--wrap=free -pthread -o $O/repro
$O/repro
