#!/usr/bin/env python3
"""mkside.py: on a copy of C2 (at its root), the allowance of the second lane: C3 clears a caller's allocator's blocks, so this
side clears them too.  Comparing them would stop every run with a caller's allocator at its first call."""
p = 'lib/decompress/zstd_decompress.c'
s = open(p).read()
for old, new in (('if (customMem->customAlloc == NULL) ZSTD_memset(dctx, 0, sizeof(*dctx));', 'ZSTD_memset(dctx, 0, sizeof(*dctx));'),
                 ('if (zds->customMem.customAlloc == NULL) ZSTD_memset(zds->inBuff, 0, bufferSize);', 'ZSTD_memset(zds->inBuff, 0, bufferSize);')):
    assert s.count(old) == 1, old
    s = s.replace(old, new)
open(p, 'w').write(s)
