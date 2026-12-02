#!/bin/bash
# lane2.sh SECONDS: C2 against C3 at length, on the trees check.sh left in WORK_DIR: the three builds with C3's clearing and zeroes on
# side A, three at a time, then the strict build with only the clearing on side A.  Then every guard stop, confirmed with stops.sh.
set -u
T=${1:-1800}; W=${WORK_DIR}; A=$W/tools; cd $W
export ASAN_OPTIONS=detect_leaks=0:suppressions=$A/asan.supp J=${J:-1}
rm -rf $W/c2z2; cp -r $W/c2 $W/c2z2; (cd $W/c2z2; python3 "$A/mkside.py")
for v in v rv n; do SIDE_A=$W/c2y "$A/camp.sh" $v l2-$v fuzz $W/c3h | tail -1; done
SIDE_A=$W/c2z2 "$A/camp.sh" n l2-strict fuzz $W/c3h | tail -1
for v in v rv n; do ( GP_NOSTOP=24 TMO=$T "$A/go.sh" l2-$v 1000000000 $W/seeds $W/seedsX | tail -12 ) & done; wait
TMO=$T "$A/go.sh" l2-strict 1000000000 $W/seeds $W/seedsX | tail -12
for n in l2-v l2-rv l2-n; do GP_NOSTOP=24 "$A/stops.sh" $n; done
"$A/stops.sh" l2-strict
echo LANE2-DONE
