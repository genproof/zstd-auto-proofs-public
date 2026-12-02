#!/bin/bash
# go.sh NAME RUNS [SEEDDIR...]: fuzz a built target for TMO seconds, logging everything to logs/.  It ends with one line,
# "CAMPAIGN NAME OK: ..." or "CAMPAIGN NAME FAILED: ...", and exits 1 on failure.  A report fails it, and so does stopping
# before MINSEC (default TMO - 60), for whatever reason: a campaign that ends early is not a campaign.
W=${WORK_DIR}; N=$1; R=$2; shift 2
TMO=${TMO:-500}; MINSEC=${MINSEC:-$((TMO - 60))}; S0=$(date +%s)
D=$W/cr/$N-$S0; L=$W/logs/$N-$S0.log; export GP_STOPDIR=$W/cr/stops/$N; mkdir -p $D $W/c/$N $W/logs $GP_STOPDIR; cd $W/b
ASAN_OPTIONS=${ASAN_OPTIONS:-detect_leaks=0:suppressions=${WORK_DIR}/tools/asan.supp} timeout $TMO ./$N.bin -runs=$R -print_final_stats=1 -max_len=400000 -rss_limit_mb=4096 -timeout=60 -artifact_prefix=$D/ $W/c/$N "$@" > $L 2>&1
rc=$?; S=$(( $(date +%s) - S0 ))
ex=$(grep -oE '^#[0-9]+' $L | tail -1 | tr -d '#'); cv=$(grep -oE 'cov: [0-9]+' $L | tail -1); nc=$(ls $W/c/$N | wc -l)
f=$(ls -t $D/crash-* $D/oom-* $D/timeout-* $D/leak-* 2>/dev/null | head -1)
if [ -n "$f" ]; then echo "CAMPAIGN $N FAILED after ${S}s, ${ex:-0} execs: $f"; $W/tools/tri.sh ./$N.bin "$f" | head -${LINES_MAX:-30}; exit 1; fi
if [ $S -lt $MINSEC ]; then echo "CAMPAIGN $N FAILED: stopped after ${S}s of $TMO, exit $rc, log $L"; tail -5 $L | cut -c1-160; exit 1; fi
echo "CAMPAIGN $N OK: ${ex:-?} execs in ${S}s, $cv, corpus $nc, slow units $(ls $D | wc -l), guard stops $(ls $GP_STOPDIR | wc -l), exit $rc"
