#!/bin/bash
# cov.sh TREE: coverage of the patched lines.  Builds side B instrumented, replays every corpus through the
# frame-level and the function-level targets, then lists the patched lines that never ran.
set -e
W=${WORK_DIR}; H=$W/tools; T=$1; CL=${LLVM_BIN}
J=1 $H/camp.sh ${COV_VARIANT:-n} cv cov $T 2>&1 | tail -1
O=$W/b/cv
$CL/clang -O1 -g -w -DXXH_NAMESPACE=ZSTD_ -DXXH_NS -DLLVMFuzzerTestOneInput=old_test -DLLVMFuzzerInitialize=old_init -I$W/c1/lib -I$W/c1/lib/dictBuilder -I$H -c $H/fuzz.c -o $O/fuzz_old.o
$CL/clang -O1 -g -w -DXXH_NAMESPACE=ZSTD_ -DXXH_NS -I$W/c1/lib -I$W/c1/lib/common -I$H -c $H/fuzz2.c -o $O/fuzz2.o
$CL/clang $O/fuzz2.o $O/fuzz_old.o $O/replay.o $O/sideA.o $O/sideB.o -fprofile-instr-generate -o $W/b/cv2.bin
cd $W/b
export ASAN_OPTIONS=detect_leaks=0
LLVM_PROFILE_FILE=$O/f.profraw ./cv.bin "${@:2}" 2>&1 | tail -1
LLVM_PROFILE_FILE=$O/g.profraw ./cv2.bin $W/c/f3 $W/seeds2 2>&1 | tail -1
$CL/llvm-profdata merge -sparse $O/f.profraw $O/g.profraw -o $O/all.profdata
$CL/llvm-cov export -format=lcov -instr-profile=$O/all.profdata ./cv.bin > $O/all.lcov
python3 $H/covlines.py $O/all.lcov $T/lib ${COV_BASE:-$W/c1p/lib}
