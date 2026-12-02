#!/usr/bin/env python3
"""mutants9.py SHARD/N DIR...: plant a change that widens a documented fix in the instrumented fixes tree, then fuzz the
fixes-on build until it reports it.  Each fix may change behaviour at its trigger only, so each must be found.  A no-change
control must find nothing.  Survivors are classified by hand: a stop hides what follows it."""
import os, shutil, subprocess, sys, time
W = os.environ['WORK_DIR']; H = W + '/tools'
SHARD, NSH = map(int, sys.argv[1].split('/')); DIRS = sys.argv[2:]
D = 'decompress/zstd_decompress.c'
SECS = os.environ.get('MUT_SECS', '600'); VAR = os.environ.get('MUT_VARIANT', 'v'); BASE = os.environ.get('MUT_BASE', 'v9')
muts = [
 ('control (no change)', D, 'size_t ZSTD_decompressStream(ZSTD_DStream* zds', 'size_t  ZSTD_decompressStream(ZSTD_DStream* zds'),
 ('F1 wide: every frame', D, '    return zfp.dictID;\n', '    return 0;\n'),
 ('F2 wide: magicless too', D, '                        if (zds->format == ZSTD_f_zstd1 && (zds->lhSize < ZSTD_FRAMEIDSIZE || ZSTD_isSkippableFrame(zds->headerBuffer, zds->lhSize)))\n',
  '                        if ((zds->lhSize < ZSTD_FRAMEIDSIZE || ZSTD_isSkippableFrame(zds->headerBuffer, zds->lhSize)))\n'),
 ('F2 wide: one byte past the magic', D, '                        if (zds->format == ZSTD_f_zstd1 && (zds->lhSize < ZSTD_FRAMEIDSIZE || ZSTD_isSkippableFrame(zds->headerBuffer, zds->lhSize)))\n',
  '                        if (zds->format == ZSTD_f_zstd1 && (zds->lhSize <= ZSTD_FRAMEIDSIZE || ZSTD_isSkippableFrame(zds->headerBuffer, zds->lhSize)))\n'),
 ('F3 wide: no shortcut at all', D, '                && zds->lhSize == (size_t)GP_DIFF(ip, istart)) {   /* genproof F3', '                && zds->lhSize + 1 == (size_t)GP_DIFF(ip, istart)) {   /* genproof F3'),
 ('F4 wide: argument replaced always (text on main)', D, '                        if (ddict == dctx->ddictLocal) ddict = frameDDict;   /* genproof F4: selecting it frees ddict */\n', '                        ddict = frameDDict;\n'),
 ('F4 wide: without the parameter', D, '            if (dctx->refMultipleDDicts == ZSTD_rmd_refMultipleDDicts && dctx->ddictSet) {   /* genproof F4', '            if (dctx->ddictSet) {   /* genproof F4'),
 ('F5 wide: new error when cut short (text on main)', D, '    RETURN_ERROR_IF((U32)(sizeU32 + ZSTD_SKIPPABLEHEADERSIZE) < sizeU32 && sizeU32 > srcSize - skippableHeaderSize,\n                    frameParameter_unsupported, "");\n',
  '    RETURN_ERROR_IF(sizeU32 > srcSize - skippableHeaderSize, srcSize_wrong, "");\n'),
 ('F6 wide: frames of unknown size', D, 'gp_hit(16);\n                RETURN_ERROR_IF(\n                    dctx->fParams.frameContentSize != ZSTD_CONTENTSIZE_UNKNOWN\n                 && dctx->decodedSize', 'gp_hit(16);\n                RETURN_ERROR_IF(\n                    dctx->decodedSize'),
 ('F6 wide: any empty block', D, '            /* empty block */\n            if (bp.lastBlock) {\n',
  '            /* empty block */\n            RETURN_ERROR_IF(dctx->fParams.frameContentSize != ZSTD_CONTENTSIZE_UNKNOWN && dctx->decodedSize != dctx->fParams.frameContentSize, corruption_detected, "");\n            if (bp.lastBlock) {\n'),
 ('F7 wide: every one-shot call', D, 'const size_t res = ZSTD_decompressFrame(dctx, dst, dstCapacity,\n', 'const size_t res = ZSTD_decompressFrame(dctx, dst, ZSTD_getFrameContentSize(src, srcSize) < dstCapacity ? (size_t)ZSTD_getFrameContentSize(src, srcSize) : dstCapacity,\n'),
 ('F7 wide: shortcut only at exact room', D, '                && (U64)(size_t)GP_DIFF(oend, op) >= zds->fParams.frameContentSize\n                && zds->lhSize == (size_t)GP_DIFF(ip, istart)) {   /* genproof F3', '                && (U64)(size_t)GP_DIFF(oend, op) == zds->fParams.frameContentSize\n                && zds->lhSize == (size_t)GP_DIFF(ip, istart)) {   /* genproof F3'),
 ('F8 wide: reset_parameters too (text on main)', D, '        if (reset == ZSTD_reset_session_and_parameters) {\n            if (!dctx->staticSize) {', '        {\n            if (!dctx->staticSize) {'),
 ('F8 wide: session reset clears literals', D, '        dctx->isFrameDecompression = 1;\n    }\n    if ( (reset == ZSTD_reset_parameters)', '        dctx->isFrameDecompression = 1;\n        ZSTD_memset(dctx->litExtraBuffer, 0, sizeof(dctx->litExtraBuffer));\n    }\n    if ( (reset == ZSTD_reset_parameters)'),
 ('F8 wide: oversizedDuration (text on main)', D, '            ZSTD_memset(dctx->litExtraBuffer, 0, sizeof(dctx->litExtraBuffer));\n        }\n', '            dctx->oversizedDuration = 0;\n            ZSTD_memset(dctx->litExtraBuffer, 0, sizeof(dctx->litExtraBuffer));\n        }\n'),
 ('F10 wide: every one-shot entry (text on main)', D, '    DEBUGLOG(5, "ZSTD_decompressMultiFrame");\n', '    DEBUGLOG(5, "ZSTD_decompressMultiFrame");\n    if (!gpInShortcut) dctx->streamStage = zdss_init;\n'),
 ('F10 wide: failed shortcut ends at init (text on main)', D, '                        zds->streamStage = zdss_loadHeader;   /* genproof F10: the stage this call failed in */\n', ''),
 ('dictcopy wide: a DDict by reference too', 'decompress/zstd_ddict.c', '    dctx->gpDictCopy = ddict->dictBuffer != NULL;', '    dctx->gpDictCopy = 1;'),
 ('cold wide: every context starts cold', D, '    dctx->ddictIsCold = 0;\n', '    dctx->ddictIsCold = 1;\n'),
 ('zero wide: a static workspace too', D, '    if (workspaceSize < sizeof(ZSTD_DCtx)) return NULL;  /* minimum size */\n', '    if (workspaceSize < sizeof(ZSTD_DCtx)) return NULL;  /* minimum size */\n    ZSTD_memset(workspace, 0, workspaceSize);\n'),
 ('litcopy wide: never copied', 'decompress/zstd_decompress_block.c', '                    if (!HUF_isError(hufSuccess))   /* genproof: the copy only after a successful decode */\n', '                    if (0)\n'),
 ('litshift wide: never shifted', 'decompress/zstd_decompress_block.c', '                    if (!HUF_isError(hufSuccess))   /* genproof: the shift only after a successful decode */\n', '                    if (0)\n'),
 ('litslack wide: twice the zeroes', 'decompress/zstd_decompress_block.c', '        gp_zeroes(dctx->litBufferEnd);\n        ZSTD_memset(dctx->litBufferEnd, 0, WILDCOPY_OVERLENGTH);   /* genproof: the slack the literal copies over-read is written */\n        dctx->litBufferLocation = ZSTD_in_dst;', '        gp_zeroes(dctx->litBufferEnd);\n        ZSTD_memset(dctx->litBufferEnd, 0, 2 * WILDCOPY_OVERLENGTH);\n        dctx->litBufferLocation = ZSTD_in_dst;'),
 ('F10 wide: buffer-less begin too', D, 'size_t ZSTD_decompressBegin(ZSTD_DCtx* dctx)\n{\n', 'size_t ZSTD_decompressBegin(ZSTD_DCtx* dctx)\n{\n    dctx->streamStage = zdss_init;\n'),
]
if os.environ.get('MUT_ONLY'): muts = [muts[0]] + [m for m in muts if __import__('re').search(os.environ['MUT_ONLY'], m[0])]
def found(out):
    lines = out.splitlines()
    if any('arena full' in l or 'heap full' in l for l in lines): return []
    return [l for l in lines if 'DIFFERENCE' in l or 'ERROR: AddressSanitizer' in l or 'runtime error' in l or 'Assertion' in l]
env = dict(os.environ, ASAN_OPTIONS='detect_leaks=0:suppressions=%s/asan.supp' % H)
for i, m in enumerate(muts):
    if i % NSH != SHARD: continue
    name, f, o, n = m
    t = '%s/mt/w%d' % (W, SHARD); nm = 'mw%d' % SHARD
    shutil.rmtree(t, ignore_errors=True); shutil.copytree(W + '/c3h', t)
    p = '%s/lib/%s' % (t, f); s = open(p, errors='surrogateescape').read(); c = s.count(o)
    if c != 1: print((name, 'NOT APPLIED (%d matches)' % c), flush=True); continue
    open(p, 'w', errors='surrogateescape').write(s.replace(o, n))
    r = subprocess.run([H + '/camp.sh', VAR, nm, 'fuzz', t], capture_output=True, text=True, env=dict(os.environ, J='1', REUSE_A=W + '/b/%s/a' % BASE))
    if r.returncode: print((name, 'BUILD FAILED', r.stdout[-200:], r.stderr[-200:]), flush=True); continue
    t0 = time.time(); sc = '%s/mt/scrw%d' % (W, SHARD); shutil.rmtree(sc, ignore_errors=True); os.makedirs(sc)
    p = subprocess.run(['timeout', SECS, '%s/b/%s.bin' % (W, nm), '-max_len=400000', '-rss_limit_mb=4096', '-timeout=60', '-runs=2000000', '-artifact_prefix=%s/' % sc] + DIRS,
                       capture_output=True, text=True, env=env, errors='replace')
    det = found(p.stdout + p.stderr)
    print((name, ('DETECTED in %ds: %s' % (time.time() - t0, det[0][:70])) if det else 'NOT detected in %ds' % (time.time() - t0)), flush=True)
