# Testing the two patches

C1 is upstream's decoder at 01b7154f1172, C2 is C1 with Patch 1, and C3 is C2 with Patch 2. These tools check two claims:

- **C1 against C2:** nothing differs except Patch 1's known differences.
- **C2 against C3:** nothing differs up to each change's trigger.

Neither claim is proved. Each is tested, and this file says how far.

## How to run

```
UPSTREAM=<zstd at 01b7154f1172> LLVM_BIN=<clang with libFuzzer> [COQ_BIN=<clightgen bin>] [WORK_DIR=<scratch>] testing/check.sh
```

Nothing is written outside `WORK_DIR`. The steps are listed at the top of `check.sh`.

`check.sh` passes from a clean clone, in all four builds, at 60 seconds per build. `lane2.sh SECONDS` runs C2 against C3 at length on the trees it leaves. The numbers below are from longer runs.

## What is here

| Tool | What it catches |
|---|---|
| `fuzz.c`, `drv.c`, `build.sh`, `camp.sh`, `go.sh` | Two builds linked in one binary, on one arena, driven by one script of API calls. Every return value, position, allocator call, context field and caller buffer is compared exactly. |
| `hits.py`, `mkside.py` | For C2 against C3: the patched side reports each change the moment it changes something, and the comparison ends there. Each test stands apart from the change's own condition, so a wider change shows as a difference. |
| `mutants.py`, `mutants2.py`, `mutdirect.py` | Plant a change in the patched side and see whether the harness or a directed test reports it. |
| `directed/inplace.*` | Decoding with src and dst overlapping, at every offset between them. |
| `directed/edges.*`, `directed/tables.c` | Every value near each rewritten boundary, calling the functions directly, and the Huffman tables built from valid weights. |
| `directed/fixes.sh`, `f4.c`, `f578.c` | What the harness cannot reach: 4 GiB skippable frames, a frame with more content than it declares, `oversizedDuration`, frames over a set of DDicts, the hint in each format. |
| `directed/fsewrap.c` | The 341 MiB input where a bound on `charnum` would change a result. |
| `specs/` | The specs natively, under MemorySanitizer with checking copies, and in CompCert's interpreter, on a tree with any fix or entry left out. |
| `repro/`, `tests/`, `asmcmp.*`, `asmexplain.py`, `cov.sh`, `ledger.py` | Reproducers, upstream's own tests, machine code per function, line coverage of the patched lines, and one row per hunk. |

## Results

Each number below is from a run of these tools on C1, C2 and C3, before the proof.

### C1 against C2

Exact comparison, nothing masked or stopped at, except that the two blocks C2 clears are clear on C1's side too. Execs are the last count the fuzzer logged, so each is a lower bound. These campaigns are slow because each exec runs a long script of API calls on two builds, hashing whole contexts.

| Build | Execs | Seconds | Differences |
|---|---|---|---|
| clightgen's token stream, QuickProof's libc | 18,783 | 2,400 | 0 |
| same flags through the compiler, QuickProof's libc | 22,333 | 2,401 | 0 |
| same flags, host libc, trace hooks compared | 20,385 | 2,400 | 0 |
| default flags, whole API | 20,789 | 2,400 | 0 |
| upstream's default flags against `quickproof.conf`'s | 17,118 | 1,900 | 0 |
| upstream's debug asserts on | 16,384 | 2,100 | 0 |
| function level | 31,594,584 | 2,101 | 0 |
| the final tools and seeds, four builds | 2,048 to 4,096 | 600 each | 0 |

The harness's guard on static contexts stopped 175, 213, 133, 239 and 174 inputs in the first five builds. With the guard off, each crashes on both sides alike, in upstream's `ZSTD_customMalloc` on an unset allocator.

A context no decoding has begun on has never written `stage`, and a block call can leave a frame's compressed block to go on with. With asserts on, upstream's `assert(0)` in `ZSTD_nextInputType` and `assert(dctx->isFrameDecompression == 1)` in `ZSTD_decompressContinue` fire there, on each side run alone, at the same call. `drv.c` tests both exactly, on both sides, and saves the input: 2,229 stops in the asserts-on run.

Directed tests, C1 against C2, no difference:

- `directed/inplace.sh`: 476 frame, capacity and mode cases, each at every offset between src and dst.
- `directed/edges.sh`: `BIT_reloadDStream`, `ZSTD_safecopy`, `ZSTD_safecopyDstBeforeSrc`, the four sequence executors, `ZSTD_decodeSeqHeaders`, a dictionary cut at every length, and Huffman tables from 400,000 weight sets.
- `repro/`: the same output on C1 and C2, in both configurations.
- Upstream's `fuzzer`, `zstreamtest`, `zstreamtest-newapi`, `invalidDictionaries`, `decodecorpus` and `poolTests` pass on C2 in both configurations, 60 seconds each.

### Mutants of C2

46 of 67 planted changes were found by the campaigns at 1,080 seconds each. The control found nothing. One answer for each of the others:

| Mutant | Answer | Why |
|---|---|---|
| range scan one byte short | equivalent | the first in-place test comes after at least 5 header bytes, so a src starting at the last byte of dst is past `oBlockEnd` by then |
| range scan without the src half | blind spot closed | found at once on the in-place seeds and by `directed/inplace.sh`. A scan 16 bytes short and a scan without the dst half are found too |
| `BIT_reloadDStream` test `>` for `>=` | equivalent | at a distance of 8 both routes move `ptr` by `bitsConsumed >> 3` and return unfinished. `directed/edges.sh` finds no difference |
| `BIT_reloadDStream` test one early | blind spot closed | found by `directed/edges.sh` |
| `ZSTD_safecopyDstBeforeSrc` bound on `diff` | blind spot closed | found by `directed/edges.sh` |
| `ZSTD_safecopyDstBeforeSrc` room `>` for `>=` | equivalent | at exactly 32 bytes the wildcopy has length 0 and rewrites what the byte loop writes. `directed/edges.sh` finds no difference |
| `ZSTD_safecopy` `oend_w` `>` for `>=` | equivalent | the next branch makes the same `ZSTD_wildcopy` call. `directed/edges.sh` finds no difference |
| match in dictionary `>` for `>=` | blind spot closed | found by `directed/edges.sh`: the bytes past the match differ |
| `FSE_readNCount` end test `<` for `<=` | equivalent | at equality both branches reach the same `ip` and `bitCount` |
| history size for capacities under 4096 | blind spot closed | found at once on damaged frames with long offsets after 16 MiB of history, under 4096 bytes of room, which now are seeds |
| Huffman X2 skip fill, last cell, lengths 2 and 4 | equivalent | the skip is shorter than the length, so the second-level fill writes that cell afterwards. Dropping the first cell is found by `directed/tables.c` |
| Huffman X2 stream test `> 10` | equivalent | it moves the change of loop by one iteration; symbols depend only on the bits, and 5 symbols fit between reloads |
| split executor limit, two mutants | blind spot closed | found by `directed/edges.sh` |
| split literal limit `<=` for `<` | equivalent | at equality the same literals and the same match are copied either way. Reached on 9 seeded frames at the exact boundary with no difference |
| 12 bytes after a dictionary's tables | equivalent | with no content left every repeat offset is refused, with the same `dictionary_corrupted` |
| `nbSeq` header `< 3` | equivalent at the API | `directed/edges.sh` sees only the `nbSeq` output of a call that returns the same error |
| F5 planted in C2 | blind spot closed | found at once on a seed claiming 2^32 - 1 bytes and cut short. C2 against C3 sees the fix only with all the bytes there, which `directed/fixes.sh` runs |
| F11 planted in C2 | blind spot closed outside the harness | a result changes only from 341 MiB of zero-run codes, past the harness's arena. `directed/fsewrap.c` shows C1 accepting that input and the bound refusing it. F11 was in neither patch then; it is in Patch 2 now (below) |
| literal copy only after success planted in C2 | blind spot closed | found at once on a seed with a failed Huffman decode of split literals. It is part of C3, at its trigger |

Static tables, one constant changed on the patched side, no code: six of seven found at once in both the host-libc and the token-stream builds, and the control found nothing, so the two sides share no data. `BIT_mask` was not found because the decoder does not read it on x86-64: `BIT_getMiddleBits` computes the mask, no decoder object has the symbol, and neither does `src/zstd/code.v` as clightgen writes it. Only the compressor's objects do. With the decoder forced through the table, a change to entry 9 is found at once. Entry 13, the one first changed, is not found even then: by reading, no decoder call through this function asks for 13 bits.

### Coverage of the patched lines

Replaying the corpus and seeds through a coverage build:

- C2, `quickproof.conf`'s flags: 322 of 331 patched lines with code ran.
- C2, default flags: 315 of 320 ran.
- Every patched line with code ran in at least one of the two, except four lines in `FSE_peekSymbol` and `FSE_updateState`, which nothing in `lib/` calls. The five Huffman lines that `quickproof.conf`'s flags cannot reach are the fast-decode path, and they ran with default flags.
- C3 against C2: 84 of 84 lines ran.

### Machine code, C1 against C2

`results/machine-code-c1-c2.txt` gives every function that differs and the edited functions that explain it.

| Compiler and flags | Functions that differ | Explained by text | Left |
|---|---|---|---|
| gcc, `quickproof.conf` | 46 | 45 | 1 |
| gcc, default | 54 | 53 | 1 |
| clang, `quickproof.conf` | 39 | 39 | 0 |
| clang, default | 53 | 53 | 0 |

The one left in each gcc build is `ZSTD_decompressContinue.part.0`. Neither its text nor that of anything it inlines differs. gcc inlines `ZSTD_DCtx_trace_end` at both of its call sites in C1, and calls it out of line at one of them in C2, because `ZSTD_decompressFrame` grew.

### The ledger

`results/ledger-c1-c2.md` has one row per hunk of C1 against C2: 212 hunks, 8 with identical machine code in every function they touch, 194 equivalent by an argument the campaigns test, 10 known differences, 0 not established. An argument here is a reading of the hunk, not a proof.

### C2 against C3

Side A clears a caller's blocks and writes the zeroes after literals, as C3 does, because each would end nearly every comparison at once. Each other change ends the comparison at its trigger. A strict build with only the clearing on side A stops at the zeroes as well.

All from one clean clone, with the final tools:

| Build | Execs | Seconds | Differences | Guard stops |
|---|---|---|---|---|
| clightgen's token stream, QuickProof's libc | 8,192 | 1,800 | 0 | 120 |
| same flags through the compiler, QuickProof's libc | 13,308 | 1,800 | 0 | 125 |
| same flags, host libc | 13,645 | 1,800 | 0 | 128 |
| host libc, strict | 13,679 | 1,801 | 0 | 128 |

Each guard stop was replayed with the guard off, on each side alone. All 501 crash on both sides, in upstream's `ZSTD_customMalloc` on an unset allocator. 500 have the same signature. One, `6b6c6dcb61313a9a` in the QuickProof-libc build, crashes at a different call, because F10's trigger fires first, at entry 310, and the two sides run differently after it. Two inputs saved by a harness with a shorter script format do the same after the copied-dictionary trigger, at entry 1965: `781d7a2c9473f595` and `d81d2342811118f0`, replayed on that format.

With default flags C3's context is 8 bytes larger, so that build is not compared.

23 mutants that widen a change, on the token-stream build, 400 seconds each, and a control that found nothing. 19 were found by the campaign, most within seconds. The other four are found by `directed/fixes.sh`:

| Mutant | Why the campaign cannot see it | Where it shows |
|---|---|---|
| F2 for the magicless format too | the harness did not reach a partial header in that format | the hints of `f578.c` |
| F4 without the parameter test | the harness did not switch the parameter off with a set in place | mode 2 of `f4.c` |
| F4 replacing the argument for every frame | the comparison ends at the trigger, and this shows only in a later frame of the same call | mode 1 of `f4.c` |
| F8 clearing `oversizedDuration` | a heap context shows nothing, and on a static context it shows after over 100 frames | `f578.c`: the size changes at frame 127 with it and at frame 27 without, and 27 is C2's |


`directed/fixes.sh`, C2 against C3, gives exactly `directed/expected.diff`:

- F4: two frames over a set of DDicts decode right, and a freed DDict is not read.
- F5: 2^32 + 7 bytes are accepted; cut short, the error stays.
- F7: a raw or RLE block of 20 declaring 10 gives `dstSize_tooSmall` with nothing written.
- F8: on a heap context the size falls at the reset. On a static context nothing changes.

### Specs on C3

Natively, 5,000 runs each: all 44 pass. MemorySanitizer with checking copies, 2,000 runs each: all 44 without a report. CompCert's interpreter: no stop on any spec. The 10 slowest specs ran 8 seeds each that pass their assumes, each to the end (80 runs), and the other 34 ran 12 seeds with 40 seconds each, where a seed that rejects its assumes runs out of time by design. No spec is known to fail on C3.

With and without each change:

| Change | Spec | Without it |
|---|---|---|
| F1 | `api_dict_id`, `x_valid_info` | 2,378 and 681 of 5,000 native runs fail |
| F2 | `x_valid_stream` | 68 of 5,000 native runs fail |
| F4 | `res_free` | 1 of 5,000 native runs fails |
| F6 | `rj_content_size` | 640 of 5,000 native runs fail, and the interpreter stops |
| F7 | `api_untouched_output` | 190 of 5,000 native runs fail |
| F10 | `res_free`'s calls | the interpreter stops in `ZSTD_checkContinuity` on `specs/zz_stream_oneshot.c` |
| `dictcopy` | `api_reset`, `res_free`, `x_any_bufferless`, `x_any_dict_copy`, `x_any_params`, `x_valid_dict_api`, `x_valid_dict_copy` | the interpreter stops in `ZSTD_checkContinuity` |
| `cold` | `res_free` | the interpreter stops on a pointer into a freed dictionary |
| `zero` | `res_memory_stream`, `res_free`, `res_memory_oneshot` | the interpreter stops in `memcpy`, and MemorySanitizer reports in 167, 205 and 264 of 2,000 runs |
| `litcopy`, `litshift` | `rj_any_input` | the interpreter stops in `memcpy` and `memmove` with `specs/env_hufsplit.c` |
| `litslack` | `rj_any_input`, `api_reset`, `res_free`, `res_memory_oneshot`, `x_any_params` | the interpreter stops in `memcpy` with `specs/env_slack.c`, and MemorySanitizer reports in 1, 604, 1,152 and 1 of 2,000 runs |

No run shows F3, F5 or F8 to be needed: each passes 5,000 native runs and 12 interpreter seeds without it, on `api_split_invariant`; `rfc_skippable` and `api_frame_size`; and `api_reset`. They are in Patch 2 as documented bug fixes. F11 was in neither patch at the time of these runs, and is in Patch 2 now: the proof of `FSE_readNCount` needs its bound for headers that wrap `charnum`, which `rj_any_dict`, `api_reset` and `res_free` can reach with dictionaries of any length. In these runs, `rj_any_dict` and `api_reset` passed the same with and without it.

## Not established

- Equivalence of C1 and C2, and of C2 and C3 outside the triggers, is tested, not proved. No proof was run.
- `ZSTD_DISABLE_ASM` is not measured on its own, because with fast decoding off on both sides the assembly loops cannot run.
- `HUF_DISABLE_FAST_DECODE` changes a result on upstream under that flag alone. The class of streams is not characterised.
- The interpreter covers few seeds per spec: 80 runs over the 10 slowest specs, and 12 seeds for each of the others.
