#!/usr/bin/env python3
# genproof idiom patch of zstd's decoder (run at the tree root).  Each replacement
# is asserted to match exactly once, so the script fails loudly on an upstream change instead of patching
# the wrong place.  Every changed line carries a `genproof:` comment with the original.
import sys


def edit(path, pairs):
    s = open(path).read()
    for old, new in pairs:
        n = s.count(old)
        assert n == 1, (path, old[:80], n)
        s = s.replace(old, new)
    open(path, 'w').write(s)


# ZSTD_decompressFrame: `ip >= op && ip < oBlockEnd` orders pointers into src and dst, undefined in CompCert unless they
#    are in one object (Val.cmplu_bool: different blocks give only == and !=).  Pointer equality is defined there, as
#    QuickProof's memmove uses it: scan once per frame whether the two ranges meet, and order the pointers only then.
#    Ranges that do not meet can never satisfy the test: ip stays in src, op in dst, except ip at the very end of src, where
#    only an empty block is read and the limit it would set changes nothing.  Same result on every input.
edit('lib/decompress/zstd_decompress.c', [
    ('/*! ZSTD_decompressFrame() :\n',
     '/* genproof: do the ranges [ip, ip + srcSize) and [op, op + dstCapacity) meet? */\n'
     'static int ZSTD_gpRangesMeet(const BYTE* ip, size_t srcSize, const BYTE* op, size_t dstCapacity)\n'
     '{\n'
     '    size_t i;\n'
     '    if (srcSize == 0 || dstCapacity == 0) return 0;\n'
     '    for (i = 0; i < dstCapacity; i++) if (op + i == ip) return 1;\n'
     '    for (i = 0; i < srcSize; i++) if (ip + i == op) return 1;\n'
     '    return 0;\n'
     '}\n'
     '\n'
     '/*! ZSTD_decompressFrame() :\n'),
    ('    size_t remainingSrcSize = *srcSizePtr;\n\n    DEBUGLOG(4, "ZSTD_decompressFrame (srcSize:%i)", (int)*srcSizePtr);\n',
     '    size_t remainingSrcSize = *srcSizePtr;\n'
     '    int const gpRangesMeet = ZSTD_gpRangesMeet(ip, remainingSrcSize, ostart, dstCapacity);   /* genproof: see below */\n\n'
     '    DEBUGLOG(4, "ZSTD_decompressFrame (srcSize:%i)", (int)*srcSizePtr);\n'),
    ('        if (ip >= op && ip < oBlockEnd) {',
     '        if (gpRangesMeet && ip >= op && ip < oBlockEnd) {  /* genproof: was ip >= op && ip < oBlockEnd */'),
    # ZSTD_refDictContent: previousDstEnd - prefixStart is NULL - NULL on a fresh context.
    ('    dctx->virtualStart = (const char*)dict - ((const char*)(dctx->previousDstEnd) - (const char*)(dctx->prefixStart));',
     '    dctx->virtualStart = (const char*)dict - ((const char*)(dctx->previousDstEnd) == (const char*)(dctx->prefixStart) ? 0 : ((const char*)(dctx->previousDstEnd) - (const char*)(dctx->prefixStart)));  /* genproof: was dict - (previousDstEnd - prefixStart): NULL - NULL on a fresh context */'),
])

edit('lib/decompress/zstd_decompress_block.c', [
    # ZSTD_decompressBlock_internal: an address-range test on (size_t)dst.  Implementation-defined in
    #    ISO C, undefined in CompCert (a cast pointer stays a pointer).  GP_DST_NEAR_TOP defaults to the
    #    original; quickproof.conf sets it to 0 (no object lies in the top MiB of CompCert's offsets).
    ('#include "zstd_decompress_block.h"\n',
     '#include "zstd_decompress_block.h"\n'
     '#ifndef GP_DST_NEAR_TOP   /* genproof: the address-range test, see ZSTD_decompressBlock_internal */\n'
     '#define GP_DST_NEAR_TOP(dst) (MEM_64bits() && sizeof(size_t) == sizeof(void*) && (size_t)(-1) - (size_t)(dst) < (size_t)(1 << 20))\n'
     '#endif\n'),
    ('        RETURN_ERROR_IF(MEM_64bits() && sizeof(size_t) == sizeof(void*) && (size_t)(-1) - (size_t)dst < (size_t)(1 << 20), dstSize_tooSmall,',
     '        RETURN_ERROR_IF(GP_DST_NEAR_TOP(dst), dstSize_tooSmall,  /* genproof: was MEM_64bits() && sizeof(size_t) == sizeof(void*) && (size_t)(-1) - (size_t)dst < (size_t)(1 << 20) */'),
    # ZSTD_checkContinuity: the same NULL - NULL as in ZSTD_refDictContent, on the first block of a fresh context.
    ('        dctx->virtualStart = (const char*)dst - ((const char*)(dctx->previousDstEnd) - (const char*)(dctx->prefixStart));',
     '        dctx->virtualStart = (const char*)dst - ((const char*)(dctx->previousDstEnd) == (const char*)(dctx->prefixStart) ? 0 : ((const char*)(dctx->previousDstEnd) - (const char*)(dctx->prefixStart)));  /* genproof: was dst - (previousDstEnd - prefixStart): NULL - NULL on the first call */'),
    # ZSTD_safecopy: op - ip up front, although op (dst) and ip (literals) are different objects
    #    unless ovtype says they overlap.  Computed only where it is used.
    ('    ptrdiff_t const diff = op - ip;\n'
     '    BYTE* const oend = op + length;\n'
     '\n'
     '    assert((ovtype == ZSTD_no_overlap && (diff <= -8 || diff >= 8 || op >= oend_w)) ||\n'
     '           (ovtype == ZSTD_overlap_src_before_dst && diff >= 0));\n',
     '    BYTE* const oend = op + length;\n'
     '    /* genproof: was `ptrdiff_t const diff = op - ip;` up front (and an assert on it): op and ip are\n'
     '     * different objects unless ovtype == ZSTD_overlap_src_before_dst */\n'),
    ('        assert(diff > 0);\n'
     '        ZSTD_overlapCopy8(&op, &ip, (size_t)diff);',
     '        ZSTD_overlapCopy8(&op, &ip, (size_t)(op - ip));  /* genproof: was (size_t)diff */'),
])

# ZSTD_execSequence and ZSTD_execSequenceSplitLitBuffer: iLitEnd = *litPtr + litLength and
#    oMatchEnd = op + sequenceLength are formed before they are checked, and compared: past the end of
#    the literals or of dst when the sequence does not fit (any dst that is too small).  The same tests
#    on distances inside the objects.
edit('lib/decompress/zstd_decompress_block.c', [
    ('        iLitEnd > litLimit ||\n'
     '        oMatchEnd > oend_w ||\n',
     '        litLimit - *litPtr < (ptrdiff_t)sequence.litLength ||  /* genproof: was iLitEnd > litLimit */\n'
     '        oend_w - op < (ptrdiff_t)sequenceLength ||  /* genproof: was oMatchEnd > oend_w (oMatchEnd may lie past the end of dst) */\n'),
    ('            iLitEnd > litLimit ||\n'
     '            oMatchEnd > oend_w ||\n',
     '            litLimit - *litPtr < (ptrdiff_t)sequence.litLength ||  /* genproof: was iLitEnd > litLimit */\n'
     '            oend_w - op < (ptrdiff_t)sequenceLength ||  /* genproof: was oMatchEnd > oend_w (oMatchEnd may lie past the end of dst) */\n'),
])

# ZSTD_wildcopy: dst - src up front, as in ZSTD_safecopy.
edit('lib/common/zstd_internal.h', [
    ('    ptrdiff_t diff = (BYTE*)dst - (const BYTE*)src;\n'
     '    const BYTE* ip = (const BYTE*)src;\n'
     '    BYTE* op = (BYTE*)dst;\n'
     '    BYTE* const oend = op + length;\n'
     '\n'
     '    if (ovtype == ZSTD_overlap_src_before_dst && diff < WILDCOPY_VECLEN) {',
     '    const BYTE* ip = (const BYTE*)src;\n'
     '    BYTE* op = (BYTE*)dst;\n'
     '    BYTE* const oend = op + length;\n'
     '\n'
     '    /* genproof: was `ptrdiff_t diff = dst - src;` up front: src and dst are different objects unless ovtype says they overlap */\n'
     '    if (ovtype == ZSTD_overlap_src_before_dst && (BYTE*)dst - (const BYTE*)src < WILDCOPY_VECLEN) {'),
    ('        assert(diff >= WILDCOPY_VECLEN || diff <= -WILDCOPY_VECLEN);\n', ''),
])

# BIT_reloadDStream(Fast): limitPtr = start + sizeof(bitContainer) lies past the end of a bitstream
#    shorter than 8 bytes at the end of the input; compare the distance from start instead.
edit('lib/common/bitstream.h', [
    ('    if (UNLIKELY(bitD->ptr < bitD->limitPtr))',
     '    if (UNLIKELY((size_t)(bitD->ptr - bitD->start) < sizeof(bitD->bitContainer)))  /* genproof: was bitD->ptr < bitD->limitPtr (limitPtr = start + 8 lies past a short stream) */'),
    ('    if (bitD->ptr >= bitD->limitPtr) {',
     '    if ((size_t)(bitD->ptr - bitD->start) >= sizeof(bitD->bitContainer)) {  /* genproof: was bitD->ptr >= bitD->limitPtr */'),
])

# XXH64_update (the frame checksum; XXH32 is not used by the decoder): `p + 32 <= bEnd` forms a pointer past the
#    end (or before the start) of the input when fewer bytes remain.
edit('lib/common/xxhash.h', [
    ('        if (p+32 <= bEnd) {',
     '        if ((size_t)(bEnd - p) >= 32) {  /* genproof: was p+32 <= bEnd */'),
])

# ZSTD_decompressBlock_internal: totalHistorySize = dst + blockSizeMax - virtualStart is computed for every compressed
#     block, but virtualStart is still the NULL of ZSTD_decompressBegin when the output capacity is 0
#     (ZSTD_checkContinuity sets it only for a non-empty dst): dst - NULL.  The value is dead then (it is used on
#     32-bit only, or after the dstCapacity == 0 && nbSeq > 0 error).
edit('lib/decompress/zstd_decompress_block.c', [
    ('        size_t const totalHistorySize = ZSTD_totalHistorySize(ZSTD_maybeNullPtrAdd(dst, (ptrdiff_t)blockSizeMax), (BYTE const*)dctx->virtualStart);',
     '        size_t const totalHistorySize = dstCapacity == 0 ? 0 :   /* genproof: was computed unconditionally: dst - NULL while virtualStart is NULL (capacity 0) */\n'
     '            ZSTD_totalHistorySize(ZSTD_maybeNullPtrAdd(dst, (ptrdiff_t)blockSizeMax), (BYTE const*)dctx->virtualStart);'),
])

# ZSTD_safecopy and ZSTD_safecopyDstBeforeSrc (the copies near the end of the output): the limit oend_w =
#     oend - WILDCOPY_OVERLENGTH lies before the output when it is shorter than 32 bytes, and is compared with
#     pointers into it.  Compare distances within the output instead.
edit('lib/decompress/zstd_decompress_block.c', [
    ('    if (oend <= oend_w) {\n',
     '    if (oend_w - oend >= 0) {  /* genproof: was oend <= oend_w */\n'),
    ('    if (op <= oend_w) {\n',
     '    if (oend_w - op >= 0) {  /* genproof: was op <= oend_w */\n'),
    ('    if (op <= oend - WILDCOPY_OVERLENGTH && diff < -WILDCOPY_VECLEN) {',
     '    if (oend - op >= WILDCOPY_OVERLENGTH && diff < -WILDCOPY_VECLEN) {  /* genproof: was op <= oend - WILDCOPY_OVERLENGTH */'),
])

# BIT_reloadDStream, the cautious update: `ptr - nbBytes < start` forms a pointer up to 7 bytes before the start
#     of the bitstream; when the stream begins near the start of its buffer (streaming: the block body at offset 0 of
#     inBuff or of an input chunk), that is before the object.  Compare the distance instead.
#     The interpreter cannot see it, as ccomp's malloc keeps 8 header bytes before each block.
edit('lib/common/bitstream.h', [
    ('        if (bitD->ptr - nbBytes < bitD->start) {',
     '        if ((size_t)(bitD->ptr - bitD->start) < nbBytes) {  /* genproof: was bitD->ptr - nbBytes < bitD->start */'),
])

# The four sequence executors, extDict branch: `match + sequence.matchLength <= dictEnd` forms a pointer past the
#     end of the dictionary's object when a match starts in the dictionary and runs on into dst (zstd's compressor
#     makes such frames).  ZSTD_loadDEntropy: `dictPtr+12 > dictEnd`, past the dictionary when a formatted dictionary
#     lacks its 12 repeat-offset bytes.  The same tests on signed distances inside the objects,
#     as in ZSTD_execSequence (ASan pointer-compare reports both).
p13 = 'lib/decompress/zstd_decompress_block.c'
s13 = open(p13).read()
old = '        if (match + sequence.matchLength <= dictEnd) {\n'
assert s13.count(old) == 4, s13.count(old)
s13 = s13.replace(old, '        if (dictEnd - match >= (ptrdiff_t)sequence.matchLength) {   /* genproof: was match + sequence.matchLength <= dictEnd (past the dictionary when the match runs into dst) */\n')
open(p13, 'w').write(s13)
p13 = 'lib/decompress/zstd_decompress.c'
s13 = open(p13).read()
old = '    RETURN_ERROR_IF(dictPtr+12 > dictEnd, dictionary_corrupted, "");\n'
assert s13.count(old) == 1, s13.count(old)
s13 = s13.replace(old, '    RETURN_ERROR_IF(dictEnd - dictPtr < 12, dictionary_corrupted, "");   /* genproof: was dictPtr+12 > dictEnd */\n')
open(p13, 'w').write(s13)

# ZSTD_decodeSeqHeaders: `ip+2 > iend` (nbSeq byte 0xFF) and `ip+1 > iend` form pointers past the end of the input
#     when the input ends inside or right after the nbSeq field (0 or 1 byte after 0xFF; ip == iend after the field).
#     The same tests on the distance `iend - ip` (ip <= iend always holds at both)
#     (ASan pointer-compare reports both).
p14 = 'lib/decompress/zstd_decompress_block.c'
s14 = open(p14).read()
for old, new in (('            RETURN_ERROR_IF(ip+2 > iend, srcSize_wrong, "");\n',
                  '            RETURN_ERROR_IF(iend - ip < 2, srcSize_wrong, "");   /* genproof: was ip+2 > iend */\n'),
                 ('    RETURN_ERROR_IF(ip+1 > iend, srcSize_wrong, ""); /* minimum possible size: 1 byte for symbol encoding types */\n',
                  '    RETURN_ERROR_IF(iend - ip < 1, srcSize_wrong, ""); /* minimum possible size: 1 byte for symbol encoding types */   /* genproof: was ip+1 > iend */\n')):
    assert s14.count(old) == 1, (old, s14.count(old))
    s14 = s14.replace(old, new)
open(p14, 'w').write(s14)

# FSE_readNCount_body: `ip + (bitCount>>3) <= iend-4` (after a count, and after a run of zero counts) forms a
#     pointer past the end of the table description when it ends its object and the reader is clamped to its last
#     4 bytes (a count of up to 16 bits takes bitCount to 47: ip + 5 = iend + 1; reachable only after a count, the
#     run of zeros keeps bitCount <= 34).  The same test on the distance `(iend-4) - ip` (iend-4 is inside the
#     object: hbSize >= 8), at both sites (ASan pointer-compare reports it).
p15 = 'lib/common/entropy_common.c'
s15 = open(p15).read()
old = '            if (LIKELY(ip <= iend-7) || (ip + (bitCount>>3) <= iend-4)) {\n'
assert s15.count(old) == 2, s15.count(old)
s15 = s15.replace(old, '            if (LIKELY(ip <= iend-7) || ((bitCount>>3) <= (iend-4) - ip)) {   /* genproof: was ip + (bitCount>>3) <= iend-4 */\n')
open(p15, 'w').write(s15)

# Split literals: `litPtr + sequence.litLength > dctx->litBufferEnd` (ZSTD_decompressSequences_bodySplitLitBuffer)
#     and twice in ZSTD_decompressSequencesLong_body: litPtr is in dst (the head of the split literals), litLength comes
#     from the bitstream (up to 131071), so the sum can lie far past dst's object.  The same tests on the distance
#     `litBufferEnd - litPtr` (litPtr <= litBufferEnd whenever the literals are split: litPtr only advances past a
#     passed test) (ASan pointer-compare reports it).
p16 = 'lib/decompress/zstd_decompress_block.c'
s16 = open(p16).read()
for old, new in (('                if (litPtr + sequence.litLength > dctx->litBufferEnd) break;\n',
                  '                if ((size_t)(dctx->litBufferEnd - litPtr) < sequence.litLength) break;   /* genproof: was litPtr + sequence.litLength > dctx->litBufferEnd */\n'),
                 ('            if (dctx->litBufferLocation == ZSTD_split && litPtr + sequences[(seqNb - ADVANCED_SEQS) & STORED_SEQS_MASK].litLength > dctx->litBufferEnd) {\n',
                  '            if (dctx->litBufferLocation == ZSTD_split && (size_t)(dctx->litBufferEnd - litPtr) < sequences[(seqNb - ADVANCED_SEQS) & STORED_SEQS_MASK].litLength) {   /* genproof: was litPtr + ...litLength > dctx->litBufferEnd */\n'),
                 ('            if (dctx->litBufferLocation == ZSTD_split && litPtr + sequence->litLength > dctx->litBufferEnd) {\n',
                  '            if (dctx->litBufferLocation == ZSTD_split && (size_t)(dctx->litBufferEnd - litPtr) < sequence->litLength) {   /* genproof: was litPtr + sequence->litLength > dctx->litBufferEnd */\n')):
    assert s16.count(old) == 1, (old, s16.count(old))
    s16 = s16.replace(old, new)
open(p16, 'w').write(s16)

# NULL - NULL: an empty buffer may be passed as NULL (zstd.h), and upstream's compiled code gets 0 for the distances on it.
#     CompCert has no value for it (Cop.sem_sub needs two pointers into one block).  GP_DIFF gives that 0 and leaves upstream's
#     expression wherever the pointers differ.
s17 = open('lib/decompress/zstd_decompress.c').read()
a17 = s17.index('#include "zstd_decompress_block.h"   /* ZSTD_decompressBlock_internal */\n')
s17 = (s17[:a17] + '#include "zstd_decompress_block.h"   /* ZSTD_decompressBlock_internal */\n'
       '#define GP_DIFF(a, b) ((a) == (b) ? 0 : (a) - (b))   /* genproof: a - b, with NULL - NULL as compiled code gives it */\n'
       + s17[a17 + len('#include "zstd_decompress_block.h"   /* ZSTD_decompressBlock_internal */\n'):])
for old17, new17, c17 in (
    ('(size_t)(oend-op)', '(size_t)GP_DIFF(oend, op)', None),
    ('(size_t)(oBlockEnd-op)', '(size_t)GP_DIFF(oBlockEnd, op)', None),
    ('(size_t)(iend-ip)', '(size_t)GP_DIFF(iend, ip)', None),
    ('(size_t)(iend - ip)', '(size_t)GP_DIFF(iend, ip)', None),
    ('(U64)(op-ostart)', '(U64)GP_DIFF(op, ostart)', None),
    ('return (size_t)(op-ostart);', 'return (size_t)GP_DIFF(op, ostart);', 1),
    ('return (size_t)((BYTE*)dst - (BYTE*)dststart);', 'return (size_t)GP_DIFF((BYTE*)dst, (BYTE*)dststart);', 1),
    ('input->pos = (size_t)(ip - (const char*)(input->src));', 'input->pos = (size_t)GP_DIFF(ip, (const char*)(input->src));', 1),
    ('output->pos = (size_t)(op - (char*)(output->dst));', 'output->pos = (size_t)GP_DIFF(op, (char*)(output->dst));', 1)):
    n17 = s17.count(old17)
    assert n17 >= 1 and (c17 is None or n17 == c17), (old17, n17)
    s17 = s17.replace(old17, new17)
open('lib/decompress/zstd_decompress.c', 'w').write(s17)

# The same NULL - NULL in the block decoder: an empty dst passed as NULL reaches ZSTD_decompressBlock_internal (through
#     ZSTD_decompressFrame and ZSTD_decompressContinue) and, for a block of no sequences, the three sequence bodies, whose
#     last-literals test and result compute oend - op and op - ostart on NULL.  GP_DIFF there only.
s18 = open('lib/decompress/zstd_decompress_block.c').read()
a18 = '#include "zstd_decompress_block.h"\n'
assert s18.count(a18) == 1
s18 = s18.replace(a18, a18 + '#define GP_DIFF(a, b) ((a) == (b) ? 0 : (a) - (b))   /* genproof: a - b, with NULL - NULL as compiled code gives it */\n')
for old18, new18, c18 in (
    ('        RETURN_ERROR_IF(lastLLSize > (size_t)(oend - op), dstSize_tooSmall, "");\n',
     '        RETURN_ERROR_IF(lastLLSize > (size_t)GP_DIFF(oend, op), dstSize_tooSmall, "");\n', 2),
    ('        RETURN_ERROR_IF(lastLLSize > (size_t)(oend-op), dstSize_tooSmall, "");\n',
     '        RETURN_ERROR_IF(lastLLSize > (size_t)GP_DIFF(oend, op), dstSize_tooSmall, "");\n', 3),
    ('    return (size_t)(op - ostart);\n', '    return (size_t)GP_DIFF(op, ostart);\n', 3)):
    n18 = s18.count(old18)
    assert n18 == c18, (old18, n18)
    s18 = s18.replace(old18, new18)
open('lib/decompress/zstd_decompress_block.c', 'w').write(s18)

# ZSTD_copyDDictParameters: `dictContent + dictSize` is NULL + 0 for ZSTD_createDDict(NULL, 0).  The same value, and
#     VST's typechecker takes no `+` on a null pointer.
edit('lib/decompress/zstd_ddict.c', [
    ('    dctx->dictEnd = (const BYTE*)ddict->dictContent + ddict->dictSize;\n',
     '    dctx->dictEnd = ddict->dictSize != 0 ? (const BYTE*)ddict->dictContent + ddict->dictSize : (const BYTE*)ddict->dictContent;   /* genproof: was the sum, NULL + 0 when empty */\n'),
])

# ZSTD_decompressBegin_usingDDict: `dictStart + dictSize` is the same NULL + 0 for ZSTD_createDDict(NULL, 0).  The same
#     value, and VST's typechecker takes no `+` on a null pointer.
edit('lib/decompress/zstd_decompress.c', [
    ('        const void* const dictEnd = dictStart + dictSize;\n',
     '        const void* const dictEnd = dictSize != 0 ? dictStart + dictSize : dictStart;   /* genproof: was the sum, NULL + 0 when empty */\n'),
])

print('zstdpatch: 7 files patched', file=sys.stderr)
