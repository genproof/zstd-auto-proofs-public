#!/bin/bash
# interp1.sh TREE HARNESS RUNS TIMEOUT: one harness under CompCert's interpreter, as qp interp runs it
W=${WORK_DIR}; T=$W/trees/$1; H=$2; N=${3:-6}; TO=${4:-300}
PATH=${COQ_BIN}:$PATH
cd $T; E=$T/env.c; [ -f env/$H.c ] && E=$T/env/$H.c
O=$W/interp/$1-$H.txt
CPATH=$T GP_ENV=$E timeout $TO bash quickproof/tools/interp.sh quickproof.conf harness/$H.c 1 $N > $O 2>&1; rc=$?
s=$(grep -E 'runs [0-9]+: no stop' $O | head -1 | cut -c1-60); st=$(grep -m1 -E 'Stuck state|ERROR|rror:' $O | cut -c1-110)
printf '%-24s rc=%-3s %s %s\n' $H $rc "${s:-}" "${st:-}" >> $W/interp/$1.summary
