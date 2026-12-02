#!/usr/bin/env python3
# What proving the specs needs that is not a bug fix (run at the tree root after fixes.py).  Each entry changes behaviour only
# in the case it names.  Arguments: entries to leave out, which shows what each is needed for.  Each replacement is asserted
# to match once.
import sys

D = 'lib/decompress/zstd_decompress.c'; B = 'lib/decompress/zstd_decompress_block.c'
ENTRIES = {
    # zstd's previousDstEnd is the end of its own copy of a dictionary, and ZSTD_checkContinuity compares dst with it: one
    # past the end of another object, stuck in CompCert.  The flag skips the comparison while previousDstEnd is that.
    'dictcopy': [
        ('lib/decompress/zstd_decompress_internal.h', '    int isFrameDecompression;\n',
         '    int isFrameDecompression;\n    int gpDictCopy;               /* genproof: previousDstEnd is the end of zstd\'s own copy of a dictionary; in padding */\n'),
        ('lib/decompress/zstd_ddict.c', '    dctx->previousDstEnd = dctx->dictEnd;\n',
         '    dctx->previousDstEnd = dctx->dictEnd;\n    dctx->gpDictCopy = ddict->dictBuffer != NULL;   /* genproof: a dictionary made by copy */\n'),
        (B, '    if (dstSize > 0 && dst != dctx->previousDstEnd) {   /* not contiguous */   /* genproof: was the other way round */\n',
         '    if (dstSize > 0 && (dctx->gpDictCopy || dst != dctx->previousDstEnd)) {   /* not contiguous */   /* genproof: was the other way round */\n'),
        (B, '        dctx->previousDstEnd = dst;\n', '        dctx->previousDstEnd = dst;\n        dctx->gpDictCopy = 0;   /* genproof */\n'),
        (B, '    dctx->previousDstEnd = (char*)dst + dSize;\n', '    dctx->previousDstEnd = (char*)dst + dSize;\n    dctx->gpDictCopy = 0;   /* genproof */\n'),
        (D, '    dctx->previousDstEnd = (const char*)blockStart + blockSize;\n', '    dctx->previousDstEnd = (const char*)blockStart + blockSize;\n    dctx->gpDictCopy = 0;   /* genproof */\n'),
        (D, '            dctx->previousDstEnd = (char*)dst + rSize;\n', '            dctx->previousDstEnd = (char*)dst + rSize;\n            dctx->gpDictCopy = 0;   /* genproof */\n'),
        (D, '    dctx->previousDstEnd = (const char*)dict + dictSize;\n', '    dctx->previousDstEnd = (const char*)dict + dictSize;\n    dctx->gpDictCopy = 0;   /* genproof: the caller\'s dictionary, by reference */\n'),
        (D, '    dctx->previousDstEnd = NULL;\n', '    dctx->previousDstEnd = NULL;\n    dctx->gpDictCopy = 0;   /* genproof */\n'),
    ],
    # dctx->dictEnd may point into a dictionary freed since, or into an output buffer: Patch 1's compare of the last bytes is
    # stuck there.  The flag only chooses prefetching and the long or short sequence decoder of the first block.
    'cold': [
        (D, '        dctx->ddictIsCold = (dctx->dictEnd == NULL || dictSize == 0) ? (dctx->dictEnd != dictEnd)\n'
            '                          : ((const char*)dctx->dictEnd - 1 != (const char*)dictEnd - 1);   /* genproof: was (dctx->dictEnd != dictEnd) */\n',
         '        dctx->ddictIsCold = 1;   /* genproof: was (dctx->dictEnd != dictEnd), which may point into a freed object */\n'),
    ],
    # a caller's allocator too: never-written bytes of the context and the stream buffer read as 0
    'zero': [
        (D, '        if (customMem->customAlloc == NULL) ZSTD_memset(dctx, 0, sizeof(*dctx));', '        ZSTD_memset(dctx, 0, sizeof(*dctx));'),
        (D, '                            if (zds->customMem.customAlloc == NULL) ZSTD_memset(zds->inBuff, 0, bufferSize);', '                            ZSTD_memset(zds->inBuff, 0, bufferSize);'),
    ],
    # a failed Huffman decode leaves bytes of dst it never wrote; do not copy them into the context
    'litcopy': [
        (B, '                    ZSTD_memcpy(dctx->litExtraBuffer, dctx->litBufferEnd - ZSTD_LITBUFFEREXTRASIZE, ZSTD_LITBUFFEREXTRASIZE);\n',
         '                    if (!HUF_isError(hufSuccess))   /* genproof: the copy only after a successful decode */\n'
         '                        ZSTD_memcpy(dctx->litExtraBuffer, dctx->litBufferEnd - ZSTD_LITBUFFEREXTRASIZE, ZSTD_LITBUFFEREXTRASIZE);\n'),
    ],
    # the sequence executors read up to 16 bytes past a sequence's literals: when those are in dst, write them first
    'litslack': [
        (B, '        dctx->litBufferEnd = dctx->litBuffer + litSize;\n        dctx->litBufferLocation = ZSTD_in_dst;\n',
         '        dctx->litBufferEnd = dctx->litBuffer + litSize;\n'
         '        ZSTD_memset(dctx->litBufferEnd, 0, WILDCOPY_OVERLENGTH);   /* genproof: the slack the literal copies over-read is written */\n'
         '        dctx->litBufferLocation = ZSTD_in_dst;\n'),
        (B, '            dctx->litBufferEnd = dctx->litBuffer + litSize - ZSTD_LITBUFFEREXTRASIZE;\n',
         '            dctx->litBufferEnd = dctx->litBuffer + litSize - ZSTD_LITBUFFEREXTRASIZE;\n'
         '            ZSTD_memset(dctx->litBufferEnd, 0, WILDCOPY_OVERLENGTH);   /* genproof: the slack the literal copies over-read is written */\n'),
    ],
    # after a failed Huffman decode the shift moves bytes of dst the decode never wrote
    'litshift': [
        (B, '                    ZSTD_memmove(dctx->litBuffer + ZSTD_LITBUFFEREXTRASIZE - WILDCOPY_OVERLENGTH, dctx->litBuffer, litSize - ZSTD_LITBUFFEREXTRASIZE);\n',
         '                    if (!HUF_isError(hufSuccess))   /* genproof: the shift only after a successful decode */\n'
         '                        ZSTD_memmove(dctx->litBuffer + ZSTD_LITBUFFEREXTRASIZE - WILDCOPY_OVERLENGTH, dctx->litBuffer, litSize - ZSTD_LITBUFFEREXTRASIZE);\n'),
    ],
}
for name, pairs in ENTRIES.items():
    if name in sys.argv[1:]: continue
    for path, old, new in pairs:
        s = open(path, errors='surrogateescape').read()
        assert s.count(old) == 1, (name, old[:70], s.count(old))
        open(path, 'w', errors='surrogateescape').write(s.replace(old, new))
print('proofneeds: left out', sys.argv[1:], file=sys.stderr)
