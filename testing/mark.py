#!/usr/bin/env python3
"""mark.py: on a copy of upstream (at its root), mark the two allocations C2 clears, so that the harness clears them on this
side too (fuzz.c, gp_zero_next).  Nothing else changes."""
p = 'lib/decompress/zstd_decompress.c'
s = open(p).read()
for old, new in (
    ('#include "zstd_decompress_block.h"   /* ZSTD_decompressBlock_internal */\n',
     '#include "zstd_decompress_block.h"   /* ZSTD_decompressBlock_internal */\nextern void gp_zero_next(void);\n'),
    ('(ZSTD_DCtx*)ZSTD_customMalloc(sizeof(*dctx), customMem);', '(ZSTD_DCtx*)(gp_zero_next(), ZSTD_customMalloc(sizeof(*dctx), customMem));'),
    ('zds->inBuff = (char*)ZSTD_customMalloc(bufferSize, zds->customMem);', 'zds->inBuff = (char*)(gp_zero_next(), ZSTD_customMalloc(bufferSize, zds->customMem));')):
    assert s.count(old) == 1, old
    s = s.replace(old, new)
open(p, 'w').write(s)
