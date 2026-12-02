#!/bin/bash
# check.sh: the regression check of both patches, from a clean checkout of this branch.
#   UPSTREAM=<zstd at 01b7154f1172> LLVM_BIN=<clang with libFuzzer> [COQ_BIN=<clightgen bin>] [WORK_DIR=<scratch>] [FUZZ_SECONDS=120] testing/check.sh
# It stops at the first failure.  The steps:
#   1 the patch scripts on a copy of upstream give C2 and, with Patch 2's scripts, this checkout's lib/ (C3)
#   2 clightgen accepts C2 and C3, and neither unit calls an external beyond the same six (needs COQ_BIN)
#   3 the reproducers give C1's results on C2, except the recorded known differences (repro/expected-*.diff)
#   4 C1 against C2: the two-sided harness finds no difference, in each build of camp.sh it can make
#   5 C2 against C3: the same harness finds none up to each fix's trigger
#   6 the directed tests: in-place decoding at every offset (C1 against C2), and what the harness cannot reach (C2 against C3)
#   7 the harness does find a difference planted on the patched side, so steps 4 and 5 mean something
# The rv build needs the submodule (git submodule update --init quickproof), the v build also COQ_BIN; the output says which ran.
# Nothing here writes outside WORK_DIR.
set -euo pipefail
export REPO=$(cd "$(dirname "$0")/.." && pwd)
export WORK_DIR=${WORK_DIR:-$REPO/.testing}; export LLVM_BIN=${LLVM_BIN:?the bin directory of a clang with libFuzzer}
: "${UPSTREAM:?a checkout of zstd at 01b7154f1172}"
A=$REPO/testing; FS=${FUZZ_SECONDS:-120}; export J=${J:-3}
export ASAN_OPTIONS=detect_leaks=0:suppressions=$A/asan.supp
mkdir -p "$WORK_DIR"/b "$WORK_DIR"/tmp "$WORK_DIR"/c "$WORK_DIR"/cr; cd "$WORK_DIR"
ln -sfn "$A" tools; ln -sfn "$UPSTREAM" upstream.git
say() { echo "== $*"; }

say "1 the patch scripts"
rm -rf c1p c1 c2 c3 c3h tm seeds seedsX
mkdir c1p c1 c2 c3; cp -r "$UPSTREAM/lib" c1p/lib
cp -r c1p/lib c2/lib; cp -r c1p/lib c1/lib
(cd c2; for s in zstdpatch vstpatch lawhooks asserts; do python3 "$REPO/patch/$s.py" 2>&1 | tail -1; done)
cp -r c2/lib c3/lib
(cd c3; for s in fixes proofneeds; do python3 "$REPO/patch/$s.py" 2>&1 | tail -1; done)
(cd c1; python3 "$A/mark.py")
cp -r c3 c3h; (cd c3h; python3 "$A/hits.py")
(cd "$REPO"; git ls-files lib) | while read -r f; do cmp "$REPO/$f" "c3/$f"; done
echo "the scripts give lib/"

say "2 clightgen and the units' externals"
if [ -n "${COQ_BIN:-}" ] && [ -x "$COQ_BIN/clightgen" ] && [ -f "$REPO/quickproof/tools/clight.sh" ]; then
  for t in c2 c3; do
    rm -rf cg; mkdir -p cg/patch cg/src; cp -r "$REPO/harness" "$REPO/env" "$REPO/env.c" "$REPO/quickproof.conf" cg/; cp "$REPO/patch/decoder.c" cg/patch/; cp -r $t/lib cg/lib; ln -s "$REPO/quickproof" cg/quickproof
    (cd cg; PATH=$COQ_BIN:$PATH GP=$PWD/quickproof bash quickproof/tools/clight.sh quickproof.conf > ../tmp/clight.log 2>&1)
    grep -oE 'EF_external "[a-zA-Z_0-9]+"' cg/src/zstd/code.v | sort -u | sed 's/EF_external //' | grep -v '__builtin\|__compcert' | tr -d '"' | tr '\n' ' ' | tee tmp/ext.txt; echo
    [ "$(cat tmp/ext.txt)" = "calloc memcpy memmove memset quickproof_free quickproof_malloc " ] || { echo "FAILED: the externals of $t changed"; exit 1; }
  done
else
  echo "not run: no COQ_BIN or no submodule"
fi

say "3 reproducers"
VF=(-DZSTD_DISABLE_ASM -DDYNAMIC_BMI2=0 -DZSTD_NO_INTRINSICS -DMEM_FORCE_MEMORY_ACCESS=0 -DXXH_FORCE_MEMORY_ACCESS=0
    -DXXH_FORCE_ALIGN_CHECK=0 -DZSTD_LEGACY_SUPPORT=0 -DHUF_DISABLE_FAST_DECODE)
GP=('-DGP_INPLACE(ip,op,oend)=0' '-DGP_DST_NEAR_TOP(dst)=0' -DGP_NO_STRUCT_API)
"$A/repro/run.sh" "$WORK_DIR/c1p" > tmp/up.txt
"$A/repro/run.sh" "$WORK_DIR/c2" > tmp/pd.txt
NOASM=1 "$A/repro/run.sh" "$WORK_DIR/c1p" "${VF[@]}" > tmp/upv.txt
NOASM=1 "$A/repro/run.sh" "$WORK_DIR/c2" "${VF[@]}" "${GP[@]}" > tmp/pv.txt
diff tmp/up.txt tmp/pd.txt > tmp/d.diff || true; diff -u "$A/repro/expected-default.diff" tmp/d.diff
diff tmp/upv.txt tmp/pv.txt > tmp/v.diff || true; diff -u "$A/repro/expected-verified.diff" tmp/v.diff
echo "as recorded"

python3 "$A/mkseeds.py" seeds "$UPSTREAM/tests/golden-decompression/*" > /dev/null
python3 "$A/mkframes.py" seedsX > /dev/null
V=(d n); [ -f "$REPO/quickproof/libc/libc.c" ] && V+=(rv)
[ -f "$REPO/quickproof/libc/libc.c" ] && [ -n "${COQ_BIN:-}" ] && [ -x "$COQ_BIN/clightgen" ] && V+=(v)
say "4 C1 against C2"
for v in "${V[@]}"; do
  "$A/camp.sh" $v chk-$v | tail -1
  TMO=$FS MINSEC=$((FS - 30)) "$A/go.sh" chk-$v 1000000000 "$WORK_DIR/seeds" "$WORK_DIR/seedsX"
done
say "5 C2 against C3"
# side A clears a caller's blocks and writes the zeroes after literals, as C3 does: each would end nearly every comparison at once.
# With default flags C3's context is 8 bytes larger, so d is left out here.
rm -rf c2y; cp -r c2 c2y; (cd c2y; python3 "$A/mkside.py"; python3 "$REPO/patch/proofneeds.py" dictcopy cold zero litcopy litshift 2>&1 | tail -1)
for v in "${V[@]}"; do
  [ $v = d ] && continue
  SIDE_A="$WORK_DIR/c2y" "$A/camp.sh" $v chk2-$v fuzz "$WORK_DIR/c3h" | tail -1
  GP_NOSTOP=24 TMO=$FS MINSEC=$((FS - 30)) "$A/go.sh" chk2-$v 1000000000 "$WORK_DIR/seeds" "$WORK_DIR/seedsX"
done
echo "ran: ${V[*]}"

say "6 directed tests"
"$A/directed/inplace.sh" "$WORK_DIR/c1p/lib" "$WORK_DIR/c2/lib" "$WORK_DIR/tmp/ip"
"$A/directed/edges.sh" "$WORK_DIR/c1p/lib" "$WORK_DIR/c2/lib" "$WORK_DIR/tmp/ed"
"$A/directed/fixes.sh" "$WORK_DIR/c2/lib" "$WORK_DIR/c3/lib" "$WORK_DIR/tmp/fx" > tmp/fixes.txt || true   # its last command is a diff, and the two trees differ
diff -u "$A/directed/expected.diff" <(sed -n '/^---- /,$p' tmp/fixes.txt)
echo "as recorded"

say "7 the harness sees a planted difference"
rm -rf tm; cp -r c2 tm
sed -i 's/(ZSTD_DCtx\*)ZSTD_customMallocP(sizeof(\*dctx), customMem);/(ZSTD_DCtx*)ZSTD_customCallocP(sizeof(*dctx), customMem);/' tm/lib/decompress/zstd_decompress.c
cmp -s tm/lib/decompress/zstd_decompress.c c2/lib/decompress/zstd_decompress.c && { echo "FAILED: the planted change did not apply"; exit 1; }
"$A/camp.sh" d chk-m fuzz "$WORK_DIR/tm" | tail -1
mkdir -p cr/chk-m
if (cd b; timeout 300 ./chk-m.bin -runs=200 -max_len=400000 -rss_limit_mb=4096 -artifact_prefix="$WORK_DIR/cr/chk-m/" "$WORK_DIR/seeds" > "$WORK_DIR/tmp/chk-m.log" 2>&1); then
  echo "FAILED: the planted difference went unseen"; exit 1
fi
grep -q DIFFERENCE tmp/chk-m.log || { tail -5 tmp/chk-m.log; echo "FAILED: stopped, but not on a difference"; exit 1; }
grep -m1 DIFFERENCE tmp/chk-m.log | cut -c1-100
echo "ALL PASSED"
