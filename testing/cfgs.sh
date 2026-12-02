#!/bin/bash
# cfgs.sh TREE...: compile lib/common+decompress(+legacy) under upstream's optional macros; report errors and warning counts
W=${WORK_DIR}
CFGS=("" "-DDEBUGLEVEL=1" "-DDEBUGLEVEL=2" "-DDEBUGLEVEL=6" "-DZSTD_FORCE_DECOMPRESS_SEQUENCES_SHORT" "-DZSTD_FORCE_DECOMPRESS_SEQUENCES_LONG"
 "-DHUF_FORCE_DECOMPRESS_X1" "-DHUF_FORCE_DECOMPRESS_X2" "-DHUF_FORCE_DECOMPRESS_X1 -DZSTD_FORCE_DECOMPRESS_SEQUENCES_SHORT" "-DZSTD_NO_INLINE" "-DZSTD_STRIP_ERROR_STRINGS" "-DZSTD_LEGACY_SUPPORT=1" "-DZSTD_LEGACY_SUPPORT=5"
 "-DFUZZING_BUILD_MODE_UNSAFE_FOR_PRODUCTION" "-DFUZZING_BUILD_MODE_UNSAFE_FOR_PRODUCTION -DFUZZING_ASSERT_VALID_SEQUENCE" "-DZSTD_HEAPMODE=0" "-DDYNAMIC_BMI2=0" "-DZSTD_DISABLE_ASM" "-DZSTD_NO_TRACE" "-DZSTD_TRACE=0"
 "-DZSTD_DECODER_INTERNAL_BUFFER=1024" "-DMEM_FORCE_MEMORY_ACCESS=0" "-DMEM_FORCE_MEMORY_ACCESS=2" "-DZSTD_NO_INTRINSICS" "-DHUF_DISABLE_FAST_DECODE" "-DZSTD_DEPS_MALLOC_X" "-DXXH_NO_XXH3=0")
for T in "$@"; do
  for c in "${CFGS[@]}"; do
    err=0; warn=0
    for f in $T/lib/common/*.c $T/lib/decompress/*.c; do
      o=$(gcc -c -O1 -Wall -Wextra -Wunused $c -DZSTD_LEGACY_SUPPORT_DEFAULT -I$T/lib -I$T/lib/common -I$T/lib/legacy "$f" -o /dev/null 2>&1); rc=$?
      [ $rc -ne 0 ] && { err=$((err+1)); echo "$o" | grep -E 'error' | head -3; }
      warn=$((warn+$(echo "$o" | grep -c 'warning:')))
    done
    printf '%-14s %-70s errors=%d warnings=%d\n' "$(basename $T)" "${c:-(default)}" $err $warn
  done
done
