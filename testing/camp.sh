#!/bin/bash
# camp.sh VARIANT NAME [KIND [TREE_B]]: the one definition of each two-sided build, for the campaigns, the mutants, the coverage
# and check.sh alike.  Side A is C1 (or SIDE_A, C2 for the second lane), side B the patched tree.  The comparison is exact: in
# the first lane nothing is masked or stopped at; in the second, only a fix's trigger (hits.py).  One allowance: the two blocks C2
# clears are clear on C1's side too (mark.py), since 0 is one of the values C1 reads there.  KIND: as build.sh.
#   v   the very token stream of the Clight (clightgen -E of patch/decoder.c), on QuickProof's libc, against side A with the
#       same flags.  No hooks are defined: clightgen has no weak symbols.
#   rv  the same flags through the compiler, on QuickProof's libc.
#   n   the same flags through the compiler, on the host's libc, trace hooks compared.
#   d   no quickproof.conf flags on either side, the whole API: the by-value functions and the hooks.
#   x   upstream with its default flags (assembly, BMI2, intrinsics, memory access) against the quickproof.conf flags: whether
#       those flags change anything.  HUF_DISABLE_FAST_DECODE stays on both sides: it is known to change results on corrupt
#       Huffman streams, so it would stop this campaign at once.
set -euo pipefail
W=${WORK_DIR}; V=$1; N=$2; K=${3:-fuzz}; T=${4:-$W/c2}; A=${SIDE_A:-$W/c1}
case $V in
  v)  CCI=1 QPLIBC=1 DRVTRACE=0 exec $W/tools/build.sh "$N" "$A" "$T" verified "$K";;
  rv) QPLIBC=1 exec $W/tools/build.sh "$N" "$A" "$T" verified "$K" -include $W/tools/qpdeps.h -Dcalloc=qp_calloc;;
  n)  exec $W/tools/build.sh "$N" "$A" "$T" verified "$K";;
  d)  exec $W/tools/build.sh "$N" "$A" "$T" default "$K";;
  x)  ASM_A=1 ADEFS="-UZSTD_DISABLE_ASM -UDYNAMIC_BMI2 -UZSTD_NO_INTRINSICS -UMEM_FORCE_MEMORY_ACCESS -UXXH_FORCE_MEMORY_ACCESS -UXXH_FORCE_ALIGN_CHECK" DRVTRACE=0 exec $W/tools/build.sh "$N" $W/c1 "$T" verified "$K";;
  *)  echo "camp.sh: no variant $V" >&2; exit 2;;
esac
