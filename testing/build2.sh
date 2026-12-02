#!/bin/bash
# build2.sh NAME BUILT: the function-level target from the objects of h/build.sh's build BUILT (fuzz or o3 kind)
set -e
W=${WORK_DIR}; H=$W/tools; CL=${LLVM_BIN}; CC=$CL/clang
N=$1; O=$W/b/$2; T=${3:-$W/c1p}; shift 3 || true
SAN=(-fsanitize=fuzzer-no-link,address,undefined -fno-sanitize-recover=undefined -fno-sanitize=pointer-overflow,alignment,function)
DEFS=(); [ "${XXHNS:-}" = 1 ] && DEFS=(-DXXH_NAMESPACE=ZSTD_ -DXXH_NS)
$CC -O1 -g -w "${DEFS[@]}" "${SAN[@]}" -DLLVMFuzzerTestOneInput=old_test -DLLVMFuzzerInitialize=old_init -I$T/lib -I$T/lib/dictBuilder -I$H -c $H/fuzz.c -o $O/fuzz_old.o
$CC -O1 -g -w "${DEFS[@]}" "${SAN[@]}" -I$T/lib -I$T/lib/common -I$H -c $H/fuzz2.c -o $O/fuzz2.o
$CC $O/fuzz2.o $O/fuzz_old.o $O/sideA.o $O/sideB.o -fsanitize=fuzzer,address,undefined -o $W/b/$N.bin
echo built $W/b/$N.bin
