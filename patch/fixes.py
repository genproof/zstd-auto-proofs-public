#!/usr/bin/env python3
# Bug fixes F1-F8, F10 and F11 (run at the tree root on C2, before proofneeds.py).  These change zstd's behaviour on purpose, each
# only at its trigger.  SPECS.md and docs/fixes-F9-F12.md give the reasons.  Arguments: fixes to leave out, which shows what each
# is needed for.  Each replacement is asserted to match once.
import sys


FIXES = {
    'F1': [
        # F1: "Provides the dictID required to decompressed the frame ... If @return == 0 ... This is not a Zstandard
        # frame."  Since a2ff6ea78 a skippable frame's header reports its magic variant in dictID.
        ('    if (ZSTD_isError(hError)) return 0;\n    return zfp.dictID;\n',
         '    if (ZSTD_isError(hError)) return 0;\n'
         '    if (zfp.frameType == ZSTD_skippableFrame) return 0;   /* genproof F1: not a Zstandard frame (dictID holds the magic variant) */\n'
         '    return zfp.dictID;\n'),
    ],
    'F2': [
        # F2: the hint "will never request more than the remaining content of the compressed frame".  While the magic
        # number is incomplete the frame may be an empty skippable frame (8 bytes, the shortest frame); a skippable frame's
        # header is followed by no block header.
        ('                        return (MAX((size_t)ZSTD_FRAMEHEADERSIZE_MIN(zds->format), hSize) - zds->lhSize) + ZSTD_blockHeaderSize;   /* remaining header bytes + next block header */\n',
         '                        if (zds->format == ZSTD_f_zstd1 && (zds->lhSize < ZSTD_FRAMEIDSIZE || ZSTD_isSkippableFrame(zds->headerBuffer, zds->lhSize)))\n'
         '                            return (zds->lhSize < ZSTD_FRAMEIDSIZE ? (size_t)ZSTD_SKIPPABLEHEADERSIZE : hSize) - zds->lhSize;   /* genproof F2: frame type unknown (the shortest frame is an empty skippable frame) or skippable (no block header follows) */\n'
         '                        return (MAX((size_t)ZSTD_FRAMEHEADERSIZE_MIN(zds->format), hSize) - zds->lhSize) + ZSTD_blockHeaderSize;   /* remaining header bytes + next block header */\n'),
    ],
    'F3': [
        # F3: the single-pass shortcut parses the input from this call's start (istart) as a frame; when the header was
        # partly loaded by an earlier call, istart is mid-frame, and bytes there that read as a frame are "decoded" instead
        # (a valid frame reported complete without its content).  Take it only when the whole header was read in this call.
        ('                && (U64)(size_t)GP_DIFF(oend, op) >= zds->fParams.frameContentSize) {\n',
         '                && (U64)(size_t)GP_DIFF(oend, op) >= zds->fParams.frameContentSize\n'
         '                && zds->lhSize == (size_t)GP_DIFF(ip, istart)) {   /* genproof F3: istart is the frame start only if the whole header came in this call */\n'),
    ],
    'F4': [
        # F4: ZSTD_d_refMultipleDDicts: "At decompression time, the appropriate dictID is selected from the set of DDicts
        # based on the dictID in the frame."  One-shot decoding loaded the DDict referenced last and only then selected the
        # frame's (ZSTD_decodeFrameHeader -> ZSTD_DCtx_selectFrameDDict), without loading it.  Select it before loading,
        # with the lookup streaming uses (zdss_loadHeader): the frame's DDict when the set has one.  A frame the set has no
        # DDict for loads the argument, as upstream does, except that the selection frees the argument when it is the context's
        # own DDict, and upstream then reads freed memory at the next frame: in that case only, ddict follows the selection.
        ('            /* we were called from ZSTD_decompress_usingDDict */\n'
         '            FORWARD_IF_ERROR(ZSTD_decompressBegin_usingDDict(dctx, ddict), "");\n',
         '            /* we were called from ZSTD_decompress_usingDDict */\n'
         '            const ZSTD_DDict* loadDDict = ddict;\n'
         '            if (dctx->refMultipleDDicts == ZSTD_rmd_refMultipleDDicts && dctx->ddictSet) {   /* genproof F4: load the frame\'s DDict, as streaming does */\n'
         '                ZSTD_FrameHeader zfh;\n'
         '                if (ZSTD_getFrameHeader_advanced(&zfh, src, srcSize, dctx->format) == 0) {\n'
         '                    const ZSTD_DDict* const frameDDict = ZSTD_DDictHashSet_getDDict(dctx->ddictSet, zfh.dictID);\n'
         '                    if (frameDDict) {\n'
         '                        loadDDict = frameDDict;\n'
         '                        if (ddict == dctx->ddictLocal) ddict = frameDDict;   /* genproof F4: selecting it frees ddict */\n'
         '                    }\n'
         '                }\n'
         '            }\n'
         '            FORWARD_IF_ERROR(ZSTD_decompressBegin_usingDDict(dctx, loadDDict), "");\n'),
    ],
    'F5': [
        # F5: one-shot decoding and the frame-size functions refused skippable frames with 2^32 - 8 bytes of user data or
        # more (a 32-bit sum).  RFC 8878 3.1.2: User_Data up to 2^32 - 1 bytes.  Refused only if the bytes are not there, with
        # upstream's error for a frame of this size.
        ('    RETURN_ERROR_IF((U32)(sizeU32 + ZSTD_SKIPPABLEHEADERSIZE) < sizeU32,\n',
         '    RETURN_ERROR_IF((U32)(sizeU32 + ZSTD_SKIPPABLEHEADERSIZE) < sizeU32 && sizeU32 > srcSize - skippableHeaderSize,   /* genproof F5: User_Data up to 2^32 - 1 bytes */\n'),
    ],
    'F6': [
        # F6: streaming did not compare the decoded size with Frame_Content_Size when a frame ends with an empty last block.
        # The fix adds the check that a non-empty last block has.
        ('            /* empty block */\n'
         '            if (bp.lastBlock) {\n',
         '            /* empty block */\n'
         '            if (bp.lastBlock) {\n'
         '                RETURN_ERROR_IF(   /* genproof F6: the end-of-frame check of a non-empty last block, below */\n'
         '                    dctx->fParams.frameContentSize != ZSTD_CONTENTSIZE_UNKNOWN\n'
         '                 && dctx->decodedSize != dctx->fParams.frameContentSize,\n'
         '                    corruption_detected, "");\n'),
    ],
    'F7': [
        # F7: the single-pass shortcut decoded into all the output space, and its wildcopies wrote past the output.pos it
        # returns.  It now gets exactly the declared content size.
        ('                    size_t const decompressedSize = ZSTD_decompress_usingDDict(zds, op, (size_t)GP_DIFF(oend, op), istart, cSize, ZSTD_getDDict(zds));\n',
         '                    size_t const decompressedSize = ZSTD_decompress_usingDDict(zds, op, (size_t)zds->fParams.frameContentSize, istart, cSize, ZSTD_getDDict(zds));   /* genproof F7: was all the output space: no write past the output.pos returned */\n'),
    ],
    'F8': [
        # F8: zstd.h, ZSTD_DCtx_reset: "Return a DCtx to clean state."  Resetting kept the stream buffers and the literal
        # buffer: with frames that break the format, a later frame decodes differently, and can show bytes of the frame
        # decoded before the reset.  Only for ZSTD_reset_session_and_parameters, which is the clean state.
        ('        ZSTD_clearDict(dctx);\n'
         '        ZSTD_DCtx_resetParameters(dctx);\n'
         '    }\n'
         '    return 0;\n',
         '        ZSTD_clearDict(dctx);\n'
         '        ZSTD_DCtx_resetParameters(dctx);\n'
         '        if (reset == ZSTD_reset_session_and_parameters) {   /* genproof F8: a clean state: no buffers or literals kept from earlier frames */\n'
         '            if (!dctx->staticSize) {\n'
         '                ZSTD_customFreeP(dctx->inBuff, &dctx->customMem);\n'
         '                dctx->inBuff = NULL;\n'
         '                dctx->inBuffSize = 0;\n'
         '                dctx->outBuffSize = 0;\n'
         '            }\n'
         '            ZSTD_memset(dctx->litExtraBuffer, 0, sizeof(dctx->litExtraBuffer));\n'
         '        }\n'
         '    }\n'
         '    return 0;\n'),
    ],
    'F10': [
        # F10: one-shot decoding overwrites the state of a stream left inside a frame (previousDstEnd included), and the
        # stream resumed on it; ZSTD_checkContinuity then compares with a pointer into a buffer the caller may have freed.
        # Only a call that begins a frame ends the stream's frame.  The stream's own shortcut comes through here too: it sets
        # zdss_init itself after success, and after an error keeps the stage it failed in.
        ('        if (ddict) {\n'
         '            /* we were called from ZSTD_decompress_usingDDict */\n',
         '        dctx->streamStage = zdss_init;   /* genproof F10: beginning a frame ends a streaming frame left unfinished (its state is overwritten) */\n'
         '        if (ddict) {\n'
         '            /* we were called from ZSTD_decompress_usingDDict */\n'),
        ('                    if (ZSTD_isError(decompressedSize)) return decompressedSize;\n'
         '                    DEBUGLOG(4, "shortcut to single-pass ZSTD_decompress_usingDDict()");\n',
         '                    if (ZSTD_isError(decompressedSize)) {\n'
         '                        zds->streamStage = zdss_loadHeader;   /* genproof F10: the stage this call failed in */\n'
         '                        return decompressedSize;\n'
         '                    }\n'
         '                    DEBUGLOG(4, "shortcut to single-pass ZSTD_decompress_usingDDict()");\n'),
    ],
    'F11': [
        # F11: FSE_readNCount's zero-repeat loop adds 36 to the 32-bit `charnum` per 3 bytes of repeat flags and tests
        # `charnum >= maxSV1` only after the loop, so a header with 2^32 zero symbols or more (about 358 MB of repeat
        # flags, as in a dictionary that large) wraps it and decoding goes on with a count the header does not have.
        # The loop now also stops at maxSV1, and the function's existing too-many-symbols error applies.
        ('            while (repeats >= 12) {\n',
         '            while (repeats >= 12 && charnum < maxSV1) {   /* genproof F11: was (repeats >= 12) */\n'),
    ],
}
PATHS = {'F11': 'lib/common/entropy_common.c'}   # the others are in zstd_decompress.c
for name, pairs in FIXES.items():
    if name in sys.argv[1:]: continue
    path = PATHS.get(name, 'lib/decompress/zstd_decompress.c')
    s = open(path, errors='surrogateescape').read()
    for old, new in pairs:
        assert s.count(old) == 1, (name, old[:80], s.count(old))
        s = s.replace(old, new)
    open(path, 'w', errors='surrogateescape').write(s)
print('fixes: left out', sys.argv[1:], file=sys.stderr)
