#!/usr/bin/env python3
"""hits.py: run at the root of a copy of C3.  Makes the patched side report each change of Patch 2 at the moment it changes
something, and only then (fuzz.c: gp_hit).  The side's code is otherwise C3's text."""
def edit(path, pairs):
    s = open(path, errors='surrogateescape').read()
    for old, new in pairs:
        n = s.count(old)
        assert n == 1, (path, old[:90], n)
        s = s.replace(old, new)
    open(path, 'w', errors='surrogateescape').write(s)
edit('lib/decompress/zstd_decompress.c', [
  ('#include "zstd_decompress_block.h"   /* ZSTD_decompressBlock_internal */\n',
   '#include "zstd_decompress_block.h"   /* ZSTD_decompressBlock_internal */\n'
   'extern void gp_hit(int); static int gpInShortcut;\n'
   'static int gp_nz(const BYTE* p, size_t n) { size_t i; for (i = 0; i < n; i++) if (p[i]) return 1; return 0; }\n'),
  # F1, F2: the value alone.  F1 changes nothing for variant 0.  Every test below stands apart from the fix's own condition, so
  # that a wider fix shows as a difference instead of widening the stop with it
  ('    if (zfp.frameType == ZSTD_skippableFrame) return 0;   /* genproof F1: not a Zstandard frame (dictID holds the magic variant) */\n',
   '    if (zfp.frameType == ZSTD_skippableFrame && zfp.dictID) gp_hit(1);\n'
   '    if (zfp.frameType == ZSTD_skippableFrame) return 0;   /* genproof F1: not a Zstandard frame (dictID holds the magic variant) */\n'),
  ('                        if (zds->format == ZSTD_f_zstd1 && (zds->lhSize < ZSTD_FRAMEIDSIZE || ZSTD_isSkippableFrame(zds->headerBuffer, zds->lhSize)))\n',
   '                        if (zds->format == ZSTD_f_zstd1 && (zds->lhSize < ZSTD_FRAMEIDSIZE || ZSTD_isSkippableFrame(zds->headerBuffer, zds->lhSize))) gp_hit(2);\n'
   '                        if (zds->format == ZSTD_f_zstd1 && (zds->lhSize < ZSTD_FRAMEIDSIZE || ZSTD_isSkippableFrame(zds->headerBuffer, zds->lhSize)))\n'),
  # F3: the shortcut upstream would take from mid-frame
  ('            /* check for single-pass mode opportunity */\n',
   '            /* check for single-pass mode opportunity */\n'
   '            if (zds->fParams.frameContentSize != ZSTD_CONTENTSIZE_UNKNOWN && zds->fParams.frameType != ZSTD_skippableFrame\n'
   '                && (U64)(size_t)GP_DIFF(oend, op) >= zds->fParams.frameContentSize && zds->lhSize != (size_t)GP_DIFF(ip, istart)) {\n'
   '                size_t const gc = ZSTD_findFrameCompressedSize_advanced(istart, (size_t)GP_DIFF(iend, istart), zds->format);\n'
   '                if (gc <= (size_t)GP_DIFF(iend, istart)) gp_hit(13);\n'
   '            }\n'),
  # F4: another DDict than the one upstream loads, the argument
  ('    int moreThan1Frame = 0;\n', '    int moreThan1Frame = 0;\n    const ZSTD_DDict* const gpDDict0 = ddict;\n'),
  ('            const ZSTD_DDict* loadDDict = ddict;\n',
   '            if (dctx->refMultipleDDicts == ZSTD_rmd_refMultipleDDicts && dctx->ddictSet) {\n'
   '                ZSTD_FrameHeader gz;\n'
   '                if (ZSTD_getFrameHeader_advanced(&gz, src, srcSize, dctx->format) == 0) {\n'
   '                    const ZSTD_DDict* const gd = ZSTD_DDictHashSet_getDDict(dctx->ddictSet, gz.dictID);\n'
   '                    if (gd && gd != gpDDict0) gp_hit(14);\n'
   '                }\n'
   '            }\n'
   '            const ZSTD_DDict* loadDDict = ddict;\n'),
  # F5: only a frame whose bytes are all there
  ('    RETURN_ERROR_IF((U32)(sizeU32 + ZSTD_SKIPPABLEHEADERSIZE) < sizeU32 && sizeU32 > srcSize - skippableHeaderSize,   /* genproof F5: User_Data up to 2^32 - 1 bytes */\n',
   '    if ((U32)(sizeU32 + ZSTD_SKIPPABLEHEADERSIZE) < sizeU32 && sizeU32 <= srcSize - skippableHeaderSize) gp_hit(15);\n'
   '    RETURN_ERROR_IF((U32)(sizeU32 + ZSTD_SKIPPABLEHEADERSIZE) < sizeU32 && sizeU32 > srcSize - skippableHeaderSize,\n'),
  # F6
  ('                RETURN_ERROR_IF(   /* genproof F6: the end-of-frame check of a non-empty last block, below */\n',
   '                if (dctx->fParams.frameContentSize != ZSTD_CONTENTSIZE_UNKNOWN && dctx->decodedSize != dctx->fParams.frameContentSize) gp_hit(16);\n'
   '                RETURN_ERROR_IF(\n'),
  # F7: the shortcut with room past the content
  ('                    size_t const decompressedSize = ZSTD_decompress_usingDDict(zds, op, (size_t)zds->fParams.frameContentSize, istart, cSize, ZSTD_getDDict(zds));   /* genproof F7: was all the output space: no write past the output.pos returned */\n',
   '                    size_t decompressedSize;\n'
   '                    if ((size_t)GP_DIFF(oend, op) != (size_t)zds->fParams.frameContentSize) gp_hit(17);\n'
   '                    gpInShortcut = 1;\n'
   '                    decompressedSize = ZSTD_decompress_usingDDict(zds, op, (size_t)zds->fParams.frameContentSize, istart, cSize, ZSTD_getDDict(zds));\n'
   '                    gpInShortcut = 0;\n'),
  # F8: both halves of the reset, and something to clear.  The test is on the directive, not on this block: a wider block shows
  ('        if (reset == ZSTD_reset_session_and_parameters) {   /* genproof F8: a clean state: no buffers or literals kept from earlier frames */\n',
   '        if (reset == ZSTD_reset_session_and_parameters && ((!dctx->staticSize && dctx->inBuff) || gp_nz(dctx->litExtraBuffer, sizeof(dctx->litExtraBuffer)))) gp_hit(18);\n'
   '        if (reset == ZSTD_reset_session_and_parameters) {\n'),
  # F10: a frame begins on a stream left inside one
  ('        dctx->streamStage = zdss_init;   /* genproof F10: beginning a frame ends a streaming frame left unfinished (its state is overwritten) */\n',
   '        if (dctx->streamStage != zdss_init && !gpInShortcut) gp_hit(20);\n'
   '        dctx->streamStage = zdss_init;\n'),
])
# the entries of proofneeds.py that change a result: where C2 and C3 part
edit('lib/decompress/zstd_decompress.c', [
  ('        dctx->ddictIsCold = 1;   /* genproof: was (dctx->dictEnd != dictEnd), which may point into a freed object */\n',
   '        if (dctx->dictEnd == dictEnd) gp_hit(22);\n'
   '        dctx->ddictIsCold = 1;\n'),
])
edit('lib/decompress/zstd_decompress_block.c', [
  ('#include "zstd_decompress_block.h"\n',
   '#include "zstd_decompress_block.h"\nextern void gp_hit(int); extern int gp_byCopy;\n'
   'static void gp_zeroes(const unsigned char* p) { int i; for (i = 0; i < WILDCOPY_OVERLENGTH; i++) if (p[i]) { gp_hit(24); return; } }\n'),
  ('        dctx->litBufferEnd = dctx->litBuffer + litSize;\n'
   '        ZSTD_memset(dctx->litBufferEnd, 0, WILDCOPY_OVERLENGTH);',
   '        dctx->litBufferEnd = dctx->litBuffer + litSize;\n'
   '        gp_zeroes(dctx->litBufferEnd);\n'
   '        ZSTD_memset(dctx->litBufferEnd, 0, WILDCOPY_OVERLENGTH);'),
  ('            dctx->litBufferEnd = dctx->litBuffer + litSize - ZSTD_LITBUFFEREXTRASIZE;\n'
   '            ZSTD_memset(dctx->litBufferEnd, 0, WILDCOPY_OVERLENGTH);',
   '            dctx->litBufferEnd = dctx->litBuffer + litSize - ZSTD_LITBUFFEREXTRASIZE;\n'
   '            gp_zeroes(dctx->litBufferEnd);\n'
   '            ZSTD_memset(dctx->litBufferEnd, 0, WILDCOPY_OVERLENGTH);'),
  ('                    if (!HUF_isError(hufSuccess))   /* genproof: the copy only after a successful decode */\n',
   '                    if (HUF_isError(hufSuccess)) gp_hit(25);\n'
   '                    if (!HUF_isError(hufSuccess))   /* genproof: the copy only after a successful decode */\n'),
  ('    if (dstSize > 0 && (dctx->gpDictCopy || dst != dctx->previousDstEnd)) {   /* not contiguous */',
   '    if (dstSize > 0 && gp_byCopy && dst == dctx->previousDstEnd) gp_hit(26);\n'
   '    if (dstSize > 0 && (dctx->gpDictCopy || dst != dctx->previousDstEnd)) {   /* not contiguous */'),
])
# whether the DDict is a copy, apart from the entry's own flag; any other setter of previousDstEnd clears it
edit('lib/decompress/zstd_ddict.c', [
  ('    dctx->gpDictCopy = ddict->dictBuffer != NULL;   /* genproof: a dictionary made by copy */\n',
   '    dctx->gpDictCopy = ddict->dictBuffer != NULL;   /* genproof: a dictionary made by copy */\n'
   '    { extern int gp_byCopy; gp_byCopy = ddict->dictBuffer != NULL; }\n'),
])
edit('lib/decompress/zstd_decompress_block.c', [
  ('        dctx->previousDstEnd = dst;\n        dctx->gpDictCopy = 0;   /* genproof */\n',
   '        dctx->previousDstEnd = dst;\n        dctx->gpDictCopy = 0;   /* genproof */\n        gp_byCopy = 0;\n'),
])
# F11: the zero-repeat loop of FSE_readNCount stops at maxSV1, where upstream's goes on (charnum would wrap at 2^32)
edit('lib/common/entropy_common.c', [
  ('#include "error_private.h"       /* ERR_*, ERROR */\n',
   '#include "error_private.h"       /* ERR_*, ERROR */\nextern void gp_hit(int);\n'),
  ('            while (repeats >= 12 && charnum < maxSV1) {   /* genproof F11: was (repeats >= 12) */\n',
   '            while (repeats >= 12 && (charnum < maxSV1 || (gp_hit(27), 0))) {\n'),
])
print('hits: instrumented')
