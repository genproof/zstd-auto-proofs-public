#!/bin/bash
# tri.sh BIN CRASHFILE: symbolised report of one input
export ASAN_OPTIONS=symbolize=1:detect_leaks=0:suppressions=${WORK_DIR}/tools/asan.supp ASAN_SYMBOLIZER_PATH=${LLVM_BIN}/llvm-symbolizer UBSAN_OPTIONS=print_stacktrace=1
"$@" 2>&1 | grep -vE 'libFuzzer|INFO:|Running:|Executed|Seed:|deadly|^NOTE|^SUMMARY: libF|FuzzerLoop|FuzzerDriver|FuzzerMain|libc.so|\+0x[0-9a-f]+\)$' | head -${LINES_MAX:-40}
