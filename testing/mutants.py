#!/usr/bin/env python3
"""mutants.py SHARD/N [DIR...]: plant a change in C2, then fuzz the C1-against-C2 build (camp.sh v, or the function-level target)
until the harness reports it.  What counts: a difference, a sanitizer report, a failed assert; a bare signal from the harness's
own limits does not.  The groups: a no-change control that must find nothing; each change of behaviour that does not belong in
C2 (fixes.json and PLANTED); mutants of C2's own edits; and one constant changed per static table."""
import json, os, shutil, subprocess, sys, time
W = os.environ['WORK_DIR']; H = W + '/tools'
SHARD, NSH = map(int, sys.argv[1].split('/')); DIRS = sys.argv[2:]
D = 'decompress/zstd_decompress.c'; B = 'decompress/zstd_decompress_block.c'
PLANTED = [
 ('plant: calloc for the context', D, '(ZSTD_DCtx*)ZSTD_customMallocP(sizeof(*dctx), customMem);', '(ZSTD_DCtx*)ZSTD_customCallocP(sizeof(*dctx), customMem);'),
 ('plant: context not cleared', D, '        if (customMem->customAlloc == NULL) ZSTD_memset(dctx, 0, sizeof(*dctx));   /* genproof: never-written bytes read as 0 */\n', ''),
 ('plant: stream buffer not cleared', D, '                            if (zds->customMem.customAlloc == NULL) ZSTD_memset(zds->inBuff, 0, bufferSize);   /* genproof: as for the context */\n', ''),
 ('plant: custom context cleared', D, 'if (customMem->customAlloc == NULL) ZSTD_memset(dctx, 0, sizeof(*dctx));', 'ZSTD_memset(dctx, 0, sizeof(*dctx));'),
 ('plant: custom stream buffer cleared', D, 'if (zds->customMem.customAlloc == NULL) ZSTD_memset(zds->inBuff, 0, bufferSize);', 'ZSTD_memset(zds->inBuff, 0, bufferSize);'),
 ('plant: static workspace cleared', D, '    if (workspaceSize < sizeof(ZSTD_DCtx)) return NULL;  /* minimum size */\n', '    if (workspaceSize < sizeof(ZSTD_DCtx)) return NULL;  /* minimum size */\n    ZSTD_memset(workspace, 0, workspaceSize);\n'),
 ('plant: sizeof + 8', 'decompress/zstd_decompress_internal.h', '    const void* previousDstEnd;   /* detect continuity */\n', '    const void* previousDstEnd;   /* detect continuity */\n    int gpExtra[2];\n'),
 ('plant: traceCtx only with ZSTD_TRACE', 'decompress/zstd_decompress_internal.h', '    unsigned long long traceCtx;   /* genproof: was ZSTD_TraceCtx, under #if ZSTD_TRACE */\n', '#if ZSTD_TRACE\n    unsigned long long traceCtx;\n#endif\n'),
 ('plant: ddictIsCold = 1', D, '(dctx->dictEnd == NULL || dictSize == 0) ? (dctx->dictEnd != dictEnd)\n                          : ((const char*)dctx->dictEnd - 1 != (const char*)dictEnd - 1);', '1;'),
 ('plant: never in place', D, 'if (gpRangesMeet && ip >= op && ip < oBlockEnd) {', 'if (0 && ip >= op && ip < oBlockEnd) {'),
 ('plant: continuity ignored', B, '    if (dstSize > 0 && dst != dctx->previousDstEnd) {', '    if (dstSize > 0) {'),
 ('plant: zeroes after the literals', B, '    dctx->litBufferLocation = ZSTD_in_dst;\n', '    dctx->litBufferLocation = ZSTD_in_dst;\n    ZSTD_memset(dctx->litBufferEnd, 0, WILDCOPY_OVERLENGTH);\n'),
 ('plant: literal copy only after success', B, '                    ZSTD_memcpy(dctx->litExtraBuffer, dctx->litBufferEnd - ZSTD_LITBUFFEREXTRASIZE, ZSTD_LITBUFFEREXTRASIZE);\n', '                    if (!HUF_isError(hufSuccess)) ZSTD_memcpy(dctx->litExtraBuffer, dctx->litBufferEnd - ZSTD_LITBUFFEREXTRASIZE, ZSTD_LITBUFFEREXTRASIZE);\n'),
 ('new: scan stops one short', D, 'for (i = 0; i < dstCapacity; i++) if (op + i == ip) return 1;', 'for (i = 0; i + 1 < dstCapacity; i++) if (op + i == ip) return 1;'),
 ('new: scan stops 16 short', D, 'for (i = 0; i < dstCapacity; i++) if (op + i == ip) return 1;', 'for (i = 0; i + 16 < dstCapacity; i++) if (op + i == ip) return 1;'),
 ('new: scan of dst missing', D, '    for (i = 0; i < dstCapacity; i++) if (op + i == ip) return 1;\n', ''),
 ('new: scan of src missing', D, '    for (i = 0; i < srcSize; i++) if (ip + i == op) return 1;\n', ''),
 ('new: GP_DIFF wrong on equal', D, '#define GP_DIFF(a, b) ((a) == (b) ? 0 : (a) - (b))', '#define GP_DIFF(a, b) ((a) == (b) ? 1 : (a) - (b))'),
]
IDIOM = [('bitstream reload <=', 'common/bitstream.h', 'if ((size_t)(bitD->ptr - bitD->start) >= sizeof(bitD->bitContainer)) {', 'if ((size_t)(bitD->ptr - bitD->start) > sizeof(bitD->bitContainer)) {'), ('bitstream cautious <=', 'common/bitstream.h', 'if ((size_t)(bitD->ptr - bitD->start) < nbBytes) {', 'if ((size_t)(bitD->ptr - bitD->start) <= nbBytes) {'), ('xxh64 update > 32', 'common/xxhash.h', 'if ((size_t)(bEnd - p) >= 32) {', 'if ((size_t)(bEnd - p) > 32) {'), ('MEM_write64 byte', 'common/mem.h', 'p[5] = (BYTE)(value >> 40);', 'p[5] = (BYTE)(value >> 41);'), ('readNCount end test (all)', 'common/entropy_common.c', '((bitCount>>3) <= (iend-4) - ip)', '((bitCount>>3) < (iend-4) - ip)'), ('fse copy nbBits', 'common/fse.h', '    dst->nbBits = src->nbBits;\n', '    dst->nbBits = src->nbBits + 1;\n'), ('wildcopy veclen', 'common/zstd_internal.h', '(BYTE*)dst - (const BYTE*)src < WILDCOPY_VECLEN) {', '(BYTE*)dst - (const BYTE*)src < 8) {'), ('huf x2 fill cell', 'decompress/huf_decompress.c', 'ZSTD_memcpy(DTableRank + 2, &DElt2, sizeof(DElt2)); ZSTD_memcpy(DTableRank + 2 + 1, &DElt2, sizeof(DElt2));   /* genproof: was one U64 copy of two cells */\n        }\n        break;\n    case 8:', 'ZSTD_memcpy(DTableRank + 2, &DElt2, sizeof(DElt2));\n        }\n        break;\n    case 8:'), ('huf x2 stream >9', 'decompress/huf_decompress.c', '((size_t)(pEnd - p) > 9)', '((size_t)(pEnd - p) > 10)'), ('huf x1 entry', 'decompress/huf_decompress.c', 'dt[uStart+1].nbBits = D.nbBits; dt[uStart+1].byte = D.byte;', 'dt[uStart+1].nbBits = D.nbBits; dt[uStart+1].byte = D.byte ^ 1;'), ('seqCopy drops offset', 'decompress/zstd_decompress_block.c', '    dst->offset = src->offset;\n', '    dst->offset = src->offset + 1;\n'), ('safecopy oend_w', 'decompress/zstd_decompress_block.c', 'if (oend_w - oend >= 0) {', 'if (oend_w - oend > 0) {'), ('dstbeforesrc room', 'decompress/zstd_decompress_block.c', 'if (oend - op >= WILDCOPY_OVERLENGTH && diff < -WILDCOPY_VECLEN) {', 'if (oend - op > WILDCOPY_OVERLENGTH && diff < -WILDCOPY_VECLEN) {'), ('dstbeforesrc diff (upstream text)', 'decompress/zstd_decompress_block.c', 'if (oend - op >= WILDCOPY_OVERLENGTH && diff < -WILDCOPY_VECLEN) {', 'if (oend - op >= WILDCOPY_OVERLENGTH && diff < -WILDCOPY_VECLEN + 8) {'), ('execSequence split limit', 'decompress/zstd_decompress_block.c', '            oend_w - op < (ptrdiff_t)sequenceLength ||', '            oend_w - op <= (ptrdiff_t)sequenceLength + 1 ||'), ('execSequence main limit', 'decompress/zstd_decompress_block.c', '\n        oend_w - op < (ptrdiff_t)sequenceLength ||', '\n        oend_w - op <= (ptrdiff_t)sequenceLength + 1 ||'), ('match in dict (all)', 'decompress/zstd_decompress_block.c', 'if (dictEnd - match >= (ptrdiff_t)sequence.matchLength) {', 'if (dictEnd - match > (ptrdiff_t)sequence.matchLength) {'), ('split lit limit', 'decompress/zstd_decompress_block.c', 'if ((size_t)(dctx->litBufferEnd - litPtr) < sequence.litLength) break;', 'if ((size_t)(dctx->litBufferEnd - litPtr) <= sequence.litLength) break;'), ('nbSeq header', 'decompress/zstd_decompress_block.c', 'RETURN_ERROR_IF(iend - ip < 2, srcSize_wrong, "");', 'RETURN_ERROR_IF(iend - ip < 3, srcSize_wrong, "");'), ('history capacity', 'decompress/zstd_decompress_block.c', 'size_t const totalHistorySize = dstCapacity == 0 ? 0 :', 'size_t const totalHistorySize = dstCapacity < 4096 ? 0 :'), ('dentropy 12', 'decompress/zstd_decompress.c', 'RETURN_ERROR_IF(dictEnd - dictPtr < 12, dictionary_corrupted, "");', 'RETURN_ERROR_IF(dictEnd - dictPtr < 13, dictionary_corrupted, "");'), ('getBounds', 'decompress/zstd_decompress.c', '            bounds->upperBound = ZSTD_BLOCKSIZE_MAX;', '            bounds->upperBound = ZSTD_BLOCKSIZE_MAX - 1;'), ('frame info bound', 'decompress/zstd_decompress.c', '        frameSizeInfo->nbBlocks = nbBlocks;', '        frameSizeInfo->nbBlocks = nbBlocks + 1;'), ('checkOutBuffer', 'decompress/zstd_decompress.c', 'if (expect->dst == output->dst && expect->pos == output->pos && expect->size == output->size)', 'if (expect->dst == output->dst && expect->pos == output->pos)'), ('customMem copy', 'common/allocations.h', '    dst->opaque = src->opaque;\n', '    dst->opaque = NULL;\n'), ('decompress/zstd_decompress_block.c', 'ZSTD_memset(dctx->litBufferEnd, 0, WILDCOPY_OVERLENGTH);', 'ZSTD_memset(dctx->litBufferEnd, 0, WILDCOPY_OVERLENGTH - 8);')]
IDIOM2 = [('bitstream reload -1', 'common/bitstream.h', 'if ((size_t)(bitD->ptr - bitD->start) >= sizeof(bitD->bitContainer)) {', 'if ((size_t)(bitD->ptr - bitD->start) + 1 >= sizeof(bitD->bitContainer)) {'), ('bitstream cautious +1', 'common/bitstream.h', 'if ((size_t)(bitD->ptr - bitD->start) < nbBytes) {', 'if ((size_t)(bitD->ptr - bitD->start) + 1 < nbBytes) {'), ('huf x2 stream >8', 'decompress/huf_decompress.c', '((size_t)(pEnd - p) > 9)', '((size_t)(pEnd - p) > 8)'), ('safecopy wider', 'decompress/zstd_decompress_block.c', 'if (oend_w - oend >= 0) {', 'if (oend_w - oend >= -40) {'), ('dstbeforesrc short', 'decompress/zstd_decompress_block.c', 'if (oend - op >= WILDCOPY_OVERLENGTH && diff < -WILDCOPY_VECLEN) {', 'if (oend - op >= 8 && diff < -WILDCOPY_VECLEN) {'), ('execSequence limit -40', 'decompress/zstd_decompress_block.c', '        oend_w - op < (ptrdiff_t)sequenceLength ||  /* genproof: was oMatchEnd > oend_w (oMatchEnd may lie past the end of dst) */\n        (MEM_32bits()', '        oend_w - op < (ptrdiff_t)sequenceLength - 40 ||\n        (MEM_32bits()'), ('split executor limit -40', 'decompress/zstd_decompress_block.c', '            oend_w - op < (ptrdiff_t)sequenceLength ||  /* genproof: was oMatchEnd > oend_w (oMatchEnd may lie past the end of dst) */\n            (MEM_32bits()', '            oend_w - op < (ptrdiff_t)sequenceLength - 40 ||\n            (MEM_32bits()'), ('match in dict +1 (all)', 'decompress/zstd_decompress_block.c', 'if (dictEnd - match >= (ptrdiff_t)sequence.matchLength) {', 'if (dictEnd - match + 1 >= (ptrdiff_t)sequence.matchLength) {'), ('huf x2 skip fill, first cell', 'decompress/huf_decompress.c', 'ZSTD_memcpy(DTable, &DElt2, sizeof(DElt2)); ZSTD_memcpy(DTable + 1, &DElt2, sizeof(DElt2));', 'ZSTD_memcpy(DTable + 1, &DElt2, sizeof(DElt2));'),
 ('huf x2 skip fill', 'decompress/huf_decompress.c', 'ZSTD_memcpy(DTable, &DElt2, sizeof(DElt2)); ZSTD_memcpy(DTable + 1, &DElt2, sizeof(DElt2));', 'ZSTD_memcpy(DTable, &DElt2, sizeof(DElt2));'), ('fse copy symbol', 'common/fse.h', '    dst->symbol = src->symbol;\n', '    dst->symbol = src->symbol ^ 1;\n')]
IDIOM = [m for m in IDIOM if m[0] not in ('huf x2 fill cell')] + [
 ('huf x2 fill cell', 'decompress/huf_decompress.c', 'ZSTD_memcpy(DTable + 2, &DElt2, sizeof(DElt2)); ZSTD_memcpy(DTable + 2 + 1, &DElt2, sizeof(DElt2));   /* genproof: was one U64 copy of two cells */\n            break;', 'ZSTD_memcpy(DTable + 2, &DElt2, sizeof(DElt2));\n            break;')]
GUARD = [   # what the guard on static contexts could hide: each must still be found
 ('guard: static context refuses a dictionary', D, '    if (dict && dictSize != 0) {\n        dctx->ddictLocal = ZSTD_createDDict_advancedP(', '    RETURN_ERROR_IF(dctx->staticSize, memory_allocation, "");\n    if (dict && dictSize != 0) {\n        dctx->ddictLocal = ZSTD_createDDict_advancedP('),
 ('guard: static context gets a NULL allocator', D, '    dctx->inBuff = (char*)(dctx+1);\n', '    dctx->inBuff = (char*)(dctx+1);\n    dctx->customMem.customAlloc = NULL; dctx->customMem.customFree = NULL;\n'),
 ('guard: past the allocator, static context only', D, '        dctx->ddict = dctx->ddictLocal;\n        dctx->dictUses = ZSTD_use_indefinitely;\n', '        dctx->ddict = dctx->ddictLocal;\n        dctx->dictUses = dctx->staticSize ? ZSTD_use_once : ZSTD_use_indefinitely;\n'),
]
PLANT = [   # the allowance for the two cleared blocks covers those and no others
 ('plant: calloc for a DDict', 'decompress/zstd_ddict.c', '(ZSTD_DDict*) ZSTD_customMallocP(sizeof(ZSTD_DDict), customMem);', '(ZSTD_DDict*) ZSTD_customCallocP(sizeof(ZSTD_DDict), customMem);'),
 ('plant: a DDict block cleared', 'decompress/zstd_ddict.c', '        ZSTD_customMem_copy(&ddict->cMem, customMem);', '        ZSTD_memset(ddict, 0, sizeof(ZSTD_DDict)); ZSTD_customMem_copy(&ddict->cMem, customMem);'),
]
old = json.load(open(H + '/fixes.json'))
muts = [('control (no change)', D, 'size_t ZSTD_decompressStream(ZSTD_DStream* zds', 'size_t  ZSTD_decompressStream(ZSTD_DStream* zds')]
for k in sorted(old, key=lambda x: int(x[1:])):
    if k != 'F12': muts.append(('plant: ' + k, old[k]))
muts += GUARD + PLANT + PLANTED + IDIOM + IDIOM2
# one static table or constant changed on the patched side, no code: if the two sides shared static data these could not show
DATA = [
 ('data: LL_defaultDTable', B, '{ 32,  0,  5,    1},  {  0,  0,  5,    3},', '{ 32,  0,  5,    1},  {  0,  0,  5,    4},'),
 ('data: LL_base', 'decompress/zstd_decompress_internal.h', '0x2000, 0x4000, 0x8000, 0x10000 };', '0x2000, 0x4000, 0x8000, 0x10001 };'),
 ('data: BIT_mask', 'common/bitstream.h', '0xFFF,      0x1FFF,    0x3FFF,', '0xFFF,      0x1FFE,    0x3FFF,'),
 ('data: BIT_mask, read through the table', [('common/bitstream.h', '0xFFF,      0x1FFF,    0x3FFF,', '0xFFF,      0x1FFE,    0x3FFF,'),
   ('common/bitstream.h', '#if defined(__x86_64__) || defined(_M_X64)\n    return (bitContainer >> (start & regMask)) & ((((U64)1) << nbBits) - 1);', '#if 0\n    return (bitContainer >> (start & regMask)) & ((((U64)1) << nbBits) - 1);')]),
 ('data: BIT_mask entry 9, read through the table', [('common/bitstream.h', '0xFF,      0x1FF,     0x3FF,', '0xFF,      0x1FE,     0x3FF,'),
   ('common/bitstream.h', '#if defined(__x86_64__) || defined(_M_X64)\n    return (bitContainer >> (start & regMask)) & ((((U64)1) << nbBits) - 1);', '#if 0\n    return (bitContainer >> (start & regMask)) & ((((U64)1) << nbBits) - 1);')]),
 ('data: the table read, not changed', [('common/bitstream.h', '#if defined(__x86_64__) || defined(_M_X64)\n    return (bitContainer >> (start & regMask)) & ((((U64)1) << nbBits) - 1);', '#if 0\n    return (bitContainer >> (start & regMask)) & ((((U64)1) << nbBits) - 1);')]),
 ('data: repStartValue', 'common/zstd_internal.h', 'repStartValue[ZSTD_REP_NUM] = { 1, 4, 8 };', 'repStartValue[ZSTD_REP_NUM] = { 1, 4, 9 };'),
 ('data: ZSTD_did_fieldSize', 'common/zstd_internal.h', 'ZSTD_did_fieldSize[4] = { 0, 1, 2, 4 };', 'ZSTD_did_fieldSize[4] = { 0, 1, 2, 3 };'),
 ('data: ZSTD_fcs_fieldSize', 'common/zstd_internal.h', 'ZSTD_fcs_fieldSize[4] = { 0, 2, 4, 8 };', 'ZSTD_fcs_fieldSize[4] = { 0, 2, 4, 7 };'),
 ('data: ZSTD_defaultCMem', 'zstd.h', 'ZSTD_defaultCMem = { NULL, NULL, NULL };', 'ZSTD_defaultCMem = { NULL, NULL, (void*)1 };'),
]
TAG = os.environ.get('MUT_TAG', 's'); VAR = os.environ.get('MUT_VARIANT', 'v')
if os.environ.get('MUT_GROUP') == 'data': muts = [muts[0]] + DATA
if os.environ.get('MUT_ONLY'): muts = [muts[0]] + [m for m in muts if __import__('re').search(os.environ['MUT_ONLY'], m[0])]
def found(out):
    lines = out.splitlines()
    if any('arena full' in l or 'heap full' in l for l in lines): return []
    return [l for l in lines if 'DIFFERENCE' in l or 'ERROR: AddressSanitizer' in l or 'runtime error' in l or 'Assertion' in l]
env = dict(os.environ, ASAN_OPTIONS='detect_leaks=0:suppressions=%s/asan.supp' % H)
res = []
for i, m in enumerate(muts):
    if i % NSH != SHARD: continue
    name = m[0]; pairs = m[1] if len(m) == 2 else [(m[1], m[2], m[3])]
    t = '%s/mt/%s%d' % (W, TAG, SHARD); nm = 'm%s%d' % (TAG, SHARD)
    shutil.rmtree(t, ignore_errors=True); shutil.copytree(W + '/c2', t)
    bad = None
    for f, o, n in pairs:
        p = '%s/lib/%s' % (t, f); s = open(p, errors='surrogateescape').read(); c = s.count(o)
        if name.startswith('plant: F9') and c == 0: continue   # GP_DIFF stands at those positions
        if c < 1 or (c != 1 and not name.endswith('(all)')): bad = c; break
        open(p, 'w', errors='surrogateescape').write(s.replace(o, n))
    if bad is not None: print((name, 'NOT APPLIED (%d matches)' % bad), flush=True); res.append(name); continue
    r = subprocess.run([H + '/camp.sh', VAR, nm, 'fuzz', t], capture_output=True, text=True, env=dict(os.environ, J='1', REUSE_A=W + '/b/%s3/a' % VAR))
    if r.returncode: print((name, 'BUILD FAILED', r.stdout[-200:], r.stderr[-200:]), flush=True); continue
    t0 = time.time(); sc = '%s/mt/scr%s%d' % (W, TAG, SHARD); shutil.rmtree(sc, ignore_errors=True); os.makedirs(sc)
    p = subprocess.run(['timeout', os.environ.get('MUT_SECS', '900'), '%s/b/%s.bin' % (W, nm), '-max_len=400000', '-rss_limit_mb=4096', '-timeout=60', '-runs=2000000', '-artifact_prefix=%s/' % sc, '-reload=0', sc] + DIRS,
                       capture_output=True, text=True, env=env, errors='replace')
    det = found(p.stdout + p.stderr); how = 'frames'
    if not det:
        subprocess.run([H + '/build2.sh', nm + 'f', nm, W + '/c1'], capture_output=True, text=True, env=dict(os.environ, XXHNS='1'))
        p = subprocess.run(['timeout', os.environ.get('MUT_SECS2', '180'), '%s/b/%sf.bin' % (W, nm), '-max_len=20000', '-timeout=60', '-runs=100000000', '-artifact_prefix=%s/' % sc, W + '/c/f3', W + '/seeds2'],
                           capture_output=True, text=True, env=env, errors='replace')
        det = found(p.stdout + p.stderr); how = 'functions'
    print((name, ('DETECTED (%s) in %ds: %s' % (how, time.time() - t0, det[0][:70])) if det else 'NOT detected in %ds' % (time.time() - t0)), flush=True)
