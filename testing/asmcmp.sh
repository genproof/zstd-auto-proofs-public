#!/bin/bash
# asmcmp.sh CC CONFIG TREE_A TREE_B OUT: every .c of lib/ to assembly at -O3, compared function by function.
# CONFIG default: zstd's lib/Makefile flags. verified: quickproof.conf's flags; side B also its GP_* switches.
# legacy: default + ZSTD_LEGACY_SUPPORT=5 (legacy decoders are in). mt: default + ZSTD_MULTITHREAD.
set -e
CC=$1; CONF=$2; A=$3; B=$4; OUT=$5
W=${WORK_DIR}
BASE=(-O3 -DNDEBUG -g0 -fno-asynchronous-unwind-tables -ffunction-sections -fdata-sections)
GPB=()
case $CONF in
  default) F=(-DXXH_NAMESPACE=ZSTD_ -DDEBUGLEVEL=0 -DZSTD_LEGACY_SUPPORT=0);;
  legacy)  F=(-DXXH_NAMESPACE=ZSTD_ -DDEBUGLEVEL=0 -DZSTD_LEGACY_SUPPORT=5);;
  mt)      F=(-DXXH_NAMESPACE=ZSTD_ -DDEBUGLEVEL=0 -DZSTD_LEGACY_SUPPORT=0 -DZSTD_MULTITHREAD -pthread);;
  verified) F=(-DZSTD_DISABLE_ASM -DDYNAMIC_BMI2=0 -DZSTD_NO_INTRINSICS -DMEM_FORCE_MEMORY_ACCESS=0 -DXXH_FORCE_MEMORY_ACCESS=0
               -DXXH_FORCE_ALIGN_CHECK=0 -DZSTD_LEGACY_SUPPORT=0 -DHUF_DISABLE_FAST_DECODE)
           GPB=('-DGP_INPLACE(ip,op,oend)=0' '-DGP_DST_NEAR_TOP(dst)=0' -DGP_NO_STRUCT_API);;
  verified-all) F=(-DZSTD_DISABLE_ASM -DDYNAMIC_BMI2=0 -DZSTD_NO_INTRINSICS -DMEM_FORCE_MEMORY_ACCESS=0 -DXXH_FORCE_MEMORY_ACCESS=0
               -DXXH_FORCE_ALIGN_CHECK=0 -DZSTD_LEGACY_SUPPORT=0 -DHUF_DISABLE_FAST_DECODE)
           GPB=();;   # the flags alone: the compressor, dictBuilder and legacy compile only without GP_NO_STRUCT_API
esac
mkdir -p $OUT
compile() {   # compile TREE SIDE FLAGS...
  local T=$1 S=$2; shift 2
  local dirs=(common decompress)
  [ "$CONF" != verified ] && dirs+=(compress dictBuilder)
  [ "$CONF" = legacy ] && dirs+=(legacy)
  for d in "${dirs[@]}"; do for f in $T/lib/$d/*.c; do
    mkdir -p $OUT/$S/$d
    o=$OUT/$S/$d/$(basename ${f%.c}).s
    printf '%s\0' "$CC" "${BASE[@]}" "${F[@]}" "$@" -I$T/lib -I$T/lib/common -I$T/lib/legacy -fmacro-prefix-map=$T/= -S "$f" -o "$o"
    printf '\n'
  done; done
}
{ compile $A a; compile $B b "${GPB[@]}"; } > $OUT/cmds
python3 - $OUT/cmds <<'P'
import sys,subprocess,concurrent.futures as cf,os
raw=open(sys.argv[1],'rb').read().split(b'\n')
cmds=[[x.decode() for x in l.split(b'\0') if x] for l in raw if l]
def run(c):
    r=subprocess.run(c,capture_output=True,text=True)
    if r.returncode: print(' '.join(c),r.stderr[:1500]); os._exit(1)
with cf.ThreadPoolExecutor(1) as e: list(e.map(run,cmds))
P
: > $OUT/result.txt
for s in $(cd $OUT/a && find . -name '*.s' | sort); do
  python3 $W/tools/asmcmp.py $OUT/a/$s $OUT/b/$s | sed "s|\$| ${s#./}|" >> $OUT/result.txt
done
echo "$(basename $CC) $CONF: $(awk '{print $1}' $OUT/result.txt | sort | uniq -c | tr '\n' ' ')"
