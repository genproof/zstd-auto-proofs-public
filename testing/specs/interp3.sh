#!/bin/bash
# interp3.sh TREE HARNESS ENV TMO: one harness under CompCert's interpreter with a given environment
PATH=${COQ_BIN}:$PATH
W=${WORK_DIR}; T=$W/trees/$1; cd $T
CPATH=$T GP_ENV=$3 GP_INTERP_TIMEOUT=$4 bash quickproof/tools/interp.sh quickproof.conf harness/$2.c 1 1 2>&1 | grep -E "no stop|Stuck state:|Stuck subexpression|^ +[(<]" | head -3 | tr -s ' ' | tr '\n' ' ' | cut -c1-130; echo
