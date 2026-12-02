#!/usr/bin/env python3
# Upstream's debug asserts, reworded where the idiom edits changed what they test (run at the tree root after lawhooks.py).
import sys


def edit(path, pairs):
    s = open(path).read()
    for old, new in pairs:
        n = s.count(old)
        assert n == 1, (path, old[:80], n)
        s = s.replace(old, new)
    open(path, 'w').write(s)


edit('lib/common/zstd_internal.h', [
    ('    } else {\n'
     '        /* Separate out the first COPY16() call because the copy length is\n',
     '    } else {\n'
     '#if DEBUGLEVEL >= 1\n'
     '        assert((BYTE*)dst - (const BYTE*)src >= WILDCOPY_VECLEN || (BYTE*)dst - (const BYTE*)src <= -WILDCOPY_VECLEN);\n'
     '#endif\n'
     '        /* Separate out the first COPY16() call because the copy length is\n'),
])
edit('lib/decompress/zstd_decompress_block.c', [
    ('    /* genproof: was `ptrdiff_t const diff = op - ip;` up front (and an assert on it): op and ip are\n'
     '     * different objects unless ovtype == ZSTD_overlap_src_before_dst */\n',
     '    /* genproof: was `ptrdiff_t const diff = op - ip;` up front (and an assert on it): op and ip are\n'
     '     * different objects unless ovtype == ZSTD_overlap_src_before_dst */\n'
     '#if DEBUGLEVEL >= 1\n'
     '    assert((ovtype == ZSTD_no_overlap && (op - ip <= -8 || op - ip >= 8 || op >= oend_w)) ||\n'
     '           (ovtype == ZSTD_overlap_src_before_dst && op - ip >= 0));\n'
     '#endif\n'),
    ('        assert(length >= 8);\n'
     '        ZSTD_overlapCopy8(&op, &ip, (size_t)(op - ip));  /* genproof: was (size_t)diff */\n',
     '        assert(length >= 8);\n'
     '#if DEBUGLEVEL >= 1\n'
     '        assert(op - ip > 0);\n'
     '#endif\n'
     '        ZSTD_overlapCopy8(&op, &ip, (size_t)(op - ip));  /* genproof: was (size_t)diff */\n'),
])
print('asserts: 2 files patched', file=sys.stderr)
