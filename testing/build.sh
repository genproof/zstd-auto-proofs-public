#!/bin/bash
# build.sh NAME TREE_A TREE_B CONFIG KIND [extra side-B cflags...]
#   CONFIG: default | verified ; KIND: fuzz (libFuzzer+ASan+UBSan) | o3 (gcc/clang -O3, no sanitizer, replay) | cov
# Side A: the whole library of TREE_A (its compressor makes the frames). Side B: the decoder of TREE_B, symbols P_*.
set -euo pipefail
NAME=$1; TA=$2; TB=$3; CONF=$4; KIND=$5; shift 5
XB=("$@")
W=${WORK_DIR}; H=$W/tools
CL=${LLVM_BIN}
CC=${CC:-$CL/clang}
O=$W/b/$NAME; rm -rf "$O"; mkdir -p "$O/a" "$O/b"
case $CONF in
  default)  DEFS=(-DXXH_NAMESPACE=ZSTD_ -DDEBUGLEVEL=${DBG:-0} -DZSTD_LEGACY_SUPPORT=0) ; DA=(); DBX=(); ;;
  verified) BASE=(-DDEBUGLEVEL=${DBG:-0} -DZSTD_DISABLE_ASM -DDYNAMIC_BMI2=0 -DZSTD_NO_INTRINSICS -DMEM_FORCE_MEMORY_ACCESS=0
                  -DXXH_FORCE_MEMORY_ACCESS=0 -DXXH_FORCE_ALIGN_CHECK=0 -DZSTD_LEGACY_SUPPORT=0 -DHUF_DISABLE_FAST_DECODE)
            DEFS=("${BASE[@]}"); DA=(); DBX=('-DGP_INPLACE(ip,op,oend)=0' '-DGP_DST_NEAR_TOP(dst)=0' -DGP_NO_STRUCT_API);;
esac
case $KIND in
  fuzz) OPT=(-O1 -g); SAN=(-fsanitize=fuzzer-no-link,address,undefined -fno-sanitize-recover=undefined -fno-sanitize=pointer-overflow,alignment,function); LINK=(-fsanitize=fuzzer,address,undefined); MAIN=();;
  o3)   OPT=(-O3 -g0 -DNDEBUG); SAN=(); LINK=(); MAIN=($H/replay.c);;
  o3san) OPT=(-O1 -g); SAN=(-fsanitize=address,undefined -fno-sanitize-recover=undefined -fno-sanitize=pointer-overflow,alignment,function); LINK=(-fsanitize=address,undefined); MAIN=($H/replay.c);;
  cov)  OPT=(-O1 -g); SAN=(); COV=(-fprofile-instr-generate -fcoverage-mapping); LINK=(-fprofile-instr-generate); MAIN=($H/replay.c);;
esac
COV=${COV:-}
compile_lib() {   # compile_lib TREE OUTDIR SIDE-FLAGS...
  local T=$1 D=$2; shift 2
  local files=($T/lib/common/*.c $T/lib/decompress/*.c)
  [ "$D" = "$O/a" ] && files+=($T/lib/compress/*.c $T/lib/dictBuilder/*.c)
  for f in "${files[@]}"; do
    echo "$CC ${OPT[*]} -w $* -I$T/lib -I$T/lib/common -c $f -o $D/$(basename $f).o"
  done
}
J=${J:-3}
{
 [ -n "${REUSE_A:-}" ] || compile_lib "$TA" "$O/a" "${DEFS[@]}" ${ADEFS:-} "${SAN[@]}"
 [ -n "${CCI:-}" ] || compile_lib "$TB" "$O/b" "${DEFS[@]}" "${DBX[@]/#/}" "${SAN[@]}" ${COV:+-fprofile-instr-generate -fcoverage-mapping} "${XB[@]}"
} > $O/cmds
sed -i "s/'//g" $O/cmds
python3 - "$O/cmds" <<'P'
import sys,shlex,subprocess,concurrent.futures as cf,os
cmds=[l.rstrip('\n') for l in open(sys.argv[1]) if l.strip()]
def fix(c):
    # the function-like macros need their quotes
    c=c.replace('-DGP_INPLACE(ip,op,oend)=0',"'-DGP_INPLACE(ip,op,oend)=0'").replace('-DGP_DST_NEAR_TOP(dst)=0',"'-DGP_DST_NEAR_TOP(dst)=0'")
    return c
def run(c):
    r=subprocess.run(fix(c),shell=True,capture_output=True,text=True)
    if r.returncode: print(c,r.stderr[:2000]); os._exit(1)
with cf.ThreadPoolExecutor(int(os.environ.get('J','3'))) as e: list(e.map(run,cmds))
P
[ -z "${REUSE_A:-}" ] || cp "$REUSE_A"/*.o $O/a/   # side A of a build of the same variant: mutants change side B only
# .S (asm Huffman loops) in the default build
if [ "$CONF" = default ]; then
  $CC "${OPT[@]}" "${DEFS[@]}" -c $TA/lib/decompress/huf_decompress_amd64.S -o $O/a/hufasm.o
  $CC "${OPT[@]}" "${DEFS[@]}" -c $TB/lib/decompress/huf_decompress_amd64.S -o $O/b/hufasm.o
fi
[ -z "${ASM_A:-}" ] || $CC "${OPT[@]}" -c $TA/lib/decompress/huf_decompress_amd64.S -o $O/a/hufasm.o   # variant x
$CC "${OPT[@]}" -w "${DEFS[@]}" "${DA[@]}" ${EXTRA_DRV_A:-} -DZSTD_TRACE=${DRVTRACE:-1} "${SAN[@]}" -I$TA/lib -I$TA/lib/common -I$H -c $H/drv.c -o $O/a/drv.o
eval "$CC ${OPT[*]} -w ${DEFS[*]} $([ ${#DBX[@]} -gt 0 ] && printf "'%s' " "${DBX[@]}") -DZSTD_TRACE=${DRVTRACE:-1} ${SAN[*]} ${EXTRA_DRV:-} -I$TB/lib -I$TB/lib/common -I$H -c $H/drv.c -o $O/b/drv.o"
if [ -n "${CCI:-}" ]; then   # side B: the very token stream of the Clight (clight.sh's preprocessing of patch/decoder.c)
  R=${REPO}
  mkdir -p $TB/patch; cp $R/patch/decoder.c $TB/patch/
  PATH=${COQ_BIN}:$PATH clightgen -E -Dmalloc=quickproof_malloc -Dfree=quickproof_free "${DEFS[@]}" "${DBX[@]}" \
      -I$TB/lib -I$TB/lib/common -isystem "$(gcc -print-file-name=include)" -I$R/quickproof/include $TB/patch/decoder.c > $O/cc.i
  $CC "${OPT[@]}" -w -fno-builtin "${SAN[@]}" ${COV:+-fprofile-instr-generate -fcoverage-mapping} -x cpp-output -c $O/cc.i -o $O/b/cc.o
  $CC "${OPT[@]}" -w "${DEFS[@]}" "${SAN[@]}" -I$TB/lib -I$TB/lib/common -c $TB/lib/decompress/zstd_decompress_byvalue.c -o $O/b/byvalue.o   # outside the unit
  objcopy --redefine-sym memcpy=qp_memcpy --redefine-sym memmove=qp_memmove --redefine-sym memset=qp_memset --redefine-sym memcmp=qp_memcmp \
          --redefine-sym calloc=qp_calloc --redefine-sym quickproof_malloc=malloc --redefine-sym quickproof_free=free $O/b/cc.o
fi
if [ -n "${QPLIBC:-}" ]; then   # QuickProof's libc in side B
  $CC "${OPT[@]}" -w "${SAN[@]}" -Dmemcpy=qp_memcpy -Dmemmove=qp_memmove -Dmemset=qp_memset -Dmemcmp=qp_memcmp -Dcalloc=qp_calloc -Dmalloc=gp_qp_malloc \
      -c ${REPO}/quickproof/libc/libc.c -o $O/b/qplibc.o
fi
ld -r $O/a/*.o -o $O/sideA.o
ld -r $O/b/*.o -o $O/sideB.o
# both sides allocate through the harness, so that malloc against calloc shows
for s in A B; do objcopy --redefine-sym malloc=gp_malloc --redefine-sym calloc=gp_calloc --redefine-sym free=gp_free $O/side$s.o; done
# in-place decoding overlaps on purpose: memcpy goes through memmove, which ASan checks for bounds and not for overlap
for s in A B; do objcopy --redefine-sym memcpy=gp_memcpy $O/side$s.o; objcopy --redefine-sym __asan_memcpy=gp_memcpy $O/side$s.o; done
nm --defined-only -g $O/sideB.o | awk '$2 !~ /^[Ww]$/ {print $3" P_"$3}' > $O/sideB.syms
objcopy --redefine-syms=$O/sideB.syms $O/sideB.o
$CC "${OPT[@]}" -w ${SAN[@]} ${MAINX:-} -I$TA/lib -I$TA/lib/dictBuilder -I$H -c $H/fuzz.c -o $O/fuzz.o
[ ${#MAIN[@]} -gt 0 ] && $CC "${OPT[@]}" -w -c "${MAIN[@]}" -o $O/replay.o
$CC $O/fuzz.o $( [ ${#MAIN[@]} -gt 0 ] && echo $O/replay.o ) $O/sideA.o $O/sideB.o "${LINK[@]}" -o $W/b/$NAME.bin
echo built $W/b/$NAME.bin
