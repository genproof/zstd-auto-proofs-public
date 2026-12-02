#!/bin/bash
# mktree.sh NAME [LEAVE...]: a tree the spec runs can use: C2 with Patch 2's scripts, the named fixes or entries left out, and the
# harnesses, env and configuration of this checkout.  Under $W/trees/NAME.
W=${WORK_DIR}; R=${REPO}; N=$1; shift; T=$W/trees/$N
rm -rf $T; mkdir -p $T/patch $T/src; cp -r $W/c2/lib $T/lib; cp -r $R/harness $R/env $R/env.c $R/quickproof.conf $T/; cp $R/patch/decoder.c $T/patch/; ln -s $R/quickproof $T/quickproof
cd $T; python3 $R/patch/fixes.py "$@"; python3 $R/patch/proofneeds.py "$@"
