#!/bin/bash
# stops.sh NAME: confirm every input the guard stopped.  Each runs with the guard off, on each side alone, and must crash with
# the same signature on both: the SEGV, the driver's call site, and the same chain of decoder functions (the patched side's P
# suffixes taken off).
W=${WORK_DIR}; N=$1; D=${2:-$W/cr/stops/$N}; cd $W/b
export ASAN_OPTIONS=detect_leaks=0:symbolize=1:suppressions=$W/tools/asan.supp ASAN_SYMBOLIZER_PATH=${LLVM_BIN}/llvm-symbolizer
# The signature: the crash, the driver's call site, and the decoder's functions.  ZSTD_DCtx_loadDictionary is a one-line forwarder
# that the clightgen text's build tail-calls, so its frame is left out.
sig() { GP_NO_STATIC_GUARD=1 GP_ONLY=$1 timeout 60 ./$N.bin "$2" > sig.$$ 2>&1
  awk '/^    #[0-9]+ / {print $4}' sig.$$ | sed -E 's/^P_//; s/P$//' | grep -E '^(ZSTD_|HUF_|FSE_)' | grep -vx 'ZSTD_DCtx_loadDictionary' | awk '!s[$0]++' | tr '\n' ' '
  grep -m1 -oE 'drv\.c:[0-9]+' sig.$$ | tr '\n' ' '; grep -m1 -oE 'AddressSanitizer: [A-Za-z-]+' sig.$$; rm -f sig.$$; }
same=0; bad=0; none=0
for f in $D/*; do
  [ -f "$f" ] || continue
  a=$(sig A "$f"); b=$(sig B "$f")
  case "$a" in *AddressSanitizer*) ;; *) none=$((none+1)); echo "no crash on A: $f"; continue;; esac
  case "$b" in *AddressSanitizer*) ;; *) none=$((none+1)); echo "no crash on B: $f"; continue;; esac
  if [ "$a" = "$b" ]; then same=$((same+1)); else bad=$((bad+1)); echo "DIFFERENT $f"; echo "  A: $a"; echo "  B: $b"
    echo "  first trigger: $(GP_HITLOG=1 timeout 60 ./$N.bin "$f" 2>&1 | grep -m1 '^hit ')"; fi
done
echo "stops $N: same signature on both sides $same, different $bad, no crash with the guard off $none"
[ $bad = 0 ] && [ $none = 0 ]
