#!/bin/bash
# msan.sh TREE RUNS [HARNESS...]: each harness (default all) under MemorySanitizer and the checking copies of chk.h.  One line
# per harness to results/TREE-msan.txt, with the first report's place.  Sequential: one process.
W=${WORK_DIR}; TR=$1; RUNS=$2; shift 2; T=$W/trees/$TR; B=$T/msan; mkdir -p $B
CL=${LLVM_BIN}/clang
DEFS=(-DZSTD_DISABLE_ASM -DDYNAMIC_BMI2=0 -DZSTD_NO_INTRINSICS -DMEM_FORCE_MEMORY_ACCESS=0 -DXXH_FORCE_MEMORY_ACCESS=0 -DXXH_FORCE_ALIGN_CHECK=0 -DZSTD_LEGACY_SUPPORT=0 -DHUF_DISABLE_FAST_DECODE '-DGP_INPLACE(ip,op,oend)=0' '-DGP_DST_NEAR_TOP(dst)=0' -DGP_NO_STRUCT_API)
F=(-g -w -fsanitize=memory -fno-sanitize-memory-param-retval -fno-omit-frame-pointer)
cd $T
[ -f $B/lib.o ] || $CL -O1 "${F[@]}" "${DEFS[@]}" -include $W/tools/specs/chk.h -Ilib -Ilib/common -c patch/decoder.c -o $B/lib.o || exit 1
[ -f $B/drv.o ] || $CL -O1 "${F[@]}" -Iquickproof/include -c quickproof/runtime/fuzz_driver.c -o $B/drv.o || exit 1
[ $# -gt 0 ] || set -- $(ls harness/*.c | sed 's/.*\///; s/\.c$//')
OUT=$W/results/$TR-msan.txt
for h in "$@"; do
  grep -q "^$h " $OUT 2>/dev/null && continue
  e=env.c; [ -f env/$h.c ] && e=env/$h.c; eo=$B/env_$(basename $e .c).$(echo $e | tr -c 'a-z0-9' _).o
  [ -f $eo ] || $CL -O1 "${F[@]}" "${DEFS[@]}" -I. -Ilib -Ilib/common -Iquickproof/include -c $e -o $eo || { echo "$h env build failed" >> $OUT; continue; }
  $CL -O0 "${F[@]}" "${DEFS[@]}" -Ilib -Ilib/common -Iquickproof/include -Iharness -fno-delete-null-pointer-checks -Dmain=harness_main -c harness/$h.c -o $B/h_$h.o || { echo "$h harness build failed" >> $OUT; continue; }
  $CL "${F[@]}" $B/h_$h.o $B/lib.o $B/drv.o $eo -o $B/$h || { echo "$h link failed" >> $OUT; continue; }
  printf "%-22s running\n" $h >> $OUT.run; r=$(MSAN_SYMBOLIZER_PATH=$(dirname $CL)/llvm-symbolizer MSAN_OPTIONS=halt_on_error=1 timeout 1200 $B/$h $RUNS 1 0 20 2>&1); rc=$?
  sum=$(echo "$r" | grep -m1 -E '^runs [0-9]+:' | cut -c1-40); seed=$(echo "$r" | grep -m1 -E '^seed [0-9]+:' | cut -c1-50)
  where=$(echo "$r" | grep -m1 -E 'WARNING: MemorySanitizer' -A5 | grep -E '#[0-9] .* in (ZSTD|HUF|FSE|XXH|gp_chk)[A-Za-z_0-9]*' | grep -v gp_chk | head -2 | sed 's/.* in //; s/ .*//' | tr '\n' ' ')
  printf '%-22s rc=%s %s | %s | %s\n' $h $rc "$sum" "$seed" "$where" >> $OUT
done
