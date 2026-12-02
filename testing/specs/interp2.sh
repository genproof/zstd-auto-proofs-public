#!/bin/bash
# interp2.sh TREE TMO HARNESS SEED...: chosen seeds of one harness under CompCert's interpreter, TMO seconds each.  Stops at
# the first stuck state.  One line per seed to interp/TREE.long, and ccomp's tail for a stop.
W=${WORK_DIR}; TR=$1; TMO=$2; H=$3; shift 3; T=$W/trees/$TR
PATH=${COQ_BIN}:$PATH
cd $T; E=$T/env.c; [ -f env/$H.c ] && E=$T/env/$H.c
for s in "$@"; do
  O=$W/interp/$TR-$H-$s.txt; t0=$(date +%s)
  CPATH=$T GP_ENV=$E GP_INTERP_TIMEOUT=$TMO bash quickproof/tools/interp.sh quickproof.conf harness/$H.c $s 1 > $O 2>&1; rc=$?
  r=$(grep -m1 -E 'no stop' $O | cut -c1-40); st=$(grep -A1 -m1 -E 'Stuck state:' $O | tr -s ' ' | tr '\n' ' ' | cut -c1-120); as=$(grep -m1 -E 'gp_assert|assertion' $O | cut -c1-90)
  printf '%-22s seed %-6s rc=%s %4ss %s %s %s\n' $H $s $rc $(( $(date +%s) - t0 )) "$r" "$st" "$as" >> $W/interp/$TR.long
  [ $rc -ne 0 ] && break
done
