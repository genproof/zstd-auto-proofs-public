#!/bin/bash
# run.sh NAME TREE MODE SECONDS: build upstream's tests against TREE's lib and run them.
#   MODE default: zstd's flags, whole library.  MODE verified: the decoder (lib/common+decompress) from TREE with quickproof.conf's
#   flags and GP_* switches; compressor, dictBuilder and the tests with the flags alone, plus shim.c.
set -e
W=${WORK_DIR}; U=$W/upstream.git; N=$1; T=$2; MODE=$3; S=${4:-60}
O=$W/ts/$N; mkdir -p $O; cd $O
VF=(-DZSTD_DISABLE_ASM -DDYNAMIC_BMI2=0 -DZSTD_NO_INTRINSICS -DMEM_FORCE_MEMORY_ACCESS=0 -DXXH_FORCE_MEMORY_ACCESS=0 -DXXH_FORCE_ALIGN_CHECK=0 -DZSTD_LEGACY_SUPPORT=0 -DHUF_DISABLE_FAST_DECODE)
GPF=('-DGP_INPLACE(ip,op,oend)=0' '-DGP_DST_NEAR_TOP(dst)=0' -DGP_NO_STRUCT_API)
CF=(-O2 -g -w -DXXH_NAMESPACE=ZSTD_ -DZSTD_MULTITHREAD -pthread)
[ $MODE = default ] && CF+=(-DZSTD_LEGACY_SUPPORT=5)
[ $MODE = verified ] && CF+=("${VF[@]}")
L=$T/lib; [ -d $L/compress ] || L=$U/lib
cc1() { gcc "${CF[@]}" "$@"; }
for f in $U/lib/compress/*.c $U/lib/dictBuilder/*.c; do cc1 -I$U/lib -I$U/lib/common -I$U/lib/compress -c $f -o c_$(basename $f).o & done; wait
for f in $T/lib/common/*.c $T/lib/decompress/*.c; do
  # pool.c is no part of the verified decoder unit (patch/decoder.c); the compressor's threads use upstream's
  if [ $MODE = verified ] && [ $(basename $f) = pool.c ]; then cc1 -I$U/lib -I$U/lib/common -c $U/lib/common/pool.c -o d_pool.c.o &
  elif [ $MODE = verified ]; then cc1 "${GPF[@]}" -I$T/lib -I$T/lib/common -c $f -o d_$(basename $f).o & else cc1 -I$T/lib -I$T/lib/common -c $f -o d_$(basename $f).o & fi
done; wait
if [ $MODE = default ]; then gcc -c $T/lib/decompress/huf_decompress_amd64.S -o d_asm.o; for f in $U/lib/legacy/*.c; do cc1 -I$U/lib -I$U/lib/common -I$U/lib/legacy -c $f -o l_$(basename $f).o & done; wait; fi
TI=(-I$U/lib -I$U/lib/common -I$U/lib/compress -I$U/lib/dictBuilder -I$U/lib/deprecated -I$U/programs -I$U/tests -I$U/lib/legacy)
PR=($U/programs/util.c $U/programs/timefn.c $U/tests/datagencli.c)
for t in fuzzer zstreamtest invalidDictionaries decodecorpus poolTests; do
  srcs=($U/tests/$t.c $U/programs/datagen.c $U/programs/lorem.c $U/programs/util.c $U/programs/timefn.c $U/programs/benchfn.c $U/tests/seqgen.c $U/tests/loremOut.c $U/tests/external_matchfinder.c)
  objs=(*.o); [ $t = decodecorpus ] && objs=($(ls *.o | grep -v '^c_zstd_compress.c.o$'))   # it #includes zstd_compress.c
  gcc "${CF[@]}" "${TI[@]}" -DZSTD_STATIC_LINKING_ONLY "${srcs[@]}" "${objs[@]}" -lm -o $t.bin 2>&1 | grep -E 'error|undefined|multiple' | head -3 || true
  mv -f $t.bin $t.run 2>/dev/null || echo "$t: build failed"
done
rc() { local name=$1; shift; set +e; "$@" > $O/$name.out 2>&1; local r=$?; set -e; echo "$name: exit $r; last: $(tr '\r' '\n' < $O/$name.out | grep -v '^ *$' | tail -1 | cut -c1-100)"; }
rc fuzzer ./fuzzer.run -v -T${S}s -s1234
rc zstreamtest ./zstreamtest.run -v -T${S}s -s1234
rc zstreamtest-newapi ./zstreamtest.run --newapi -v -T${S}s -s4321
rc invalidDictionaries ./invalidDictionaries.run 
rc decodecorpus ./decodecorpus.run -t -T${S}s -s99
rc poolTests ./poolTests.run 
