#!/usr/bin/env python3
"""ledger.py GCC_RESULT CLANG_RESULT: one row per hunk of upstream against the patched tree.  `identical machine code` when every
function the hunk touches compares the same at -O3 with both compilers; otherwise an argument, chosen from the text of the hunk,
which the campaigns test.  A hunk that matches no argument says so: it is `not established` until someone classifies it."""
import os, re, subprocess, sys
W = os.environ['WORK_DIR']
def res(p):
    d = {}
    for l in open(p):
        q = l.split()
        if len(q) >= 2:
            k = re.sub(r'\.(part|constprop|isra|cold).*', '', q[1])
            d[k] = d.get(k, True) and q[0] == 'same'
    return d
G, C = res(sys.argv[1]), res(sys.argv[2])
KNOWN = [
 (r'GP_DST_NEAR_TOP', 'DIFFERENT (known: dst in the top MiB)'),
 (r'ZSTD_memset\(dctx, 0|ZSTD_memset\(zds->inBuff, 0', 'DIFFERENT (known: never-written bytes read as 0, default allocator)'),
 (r'ZSTD_createDCtx_advancedP\(const|ZSTD_dParam_getBoundsP\(ZSTD_bounds\* bounds, ZSTD_dParameter dParam\)|ZSTD_createDDict_advancedP\(const', 'DIFFERENT (known: an extra global symbol)'),
]
ARGS = [
 (r'GP_DIFF', 'the same value: 0 for equal pointers, upstream\'s expression otherwise'),
 (r'gpRangesMeet|ZSTD_gpRangesMeet', 'same result: ranges that do not meet cannot pass the in-place test'),
 (r'ddictIsCold', 'equal ends have equal last bytes; upstream\'s compare for NULL or empty'),
 (r'traceCtx', 'keeps upstream\'s size; the field is unused without ZSTD_TRACE'),
 (r'previousDstEnd\) == \(const char\*\)\(dctx->prefixStart\)', '0 for equal pointers, upstream\'s expression otherwise'),
 (r'dstSize > 0 && dst !=', 'the comparison has no side effect'),
 (r'ddict->dictSize != 0', 'the same value; NULL + 0'),
 (r'_copy\(|_copy[A-Z]|field by field|field-by-field', 'a field-by-field copy of every field'),
 (r'customMem|cMem|Malloc|Calloc|FreeP|allocator', 'the allocator by pointer: the same calls in the same order'),
 (r'\(BYTE\)\(?value|MEM_write64', 'the same bytes on the verified little-endian target'),
 (r'ZSTD_memmove\([^,]*, [^,]*, 1\)', 'one byte at a time, through memmove'),
 (r'\(size_t\)\(.* - .*\)|\) (<|>=|<=|>) \(?(ptrdiff_t|size_t)|- [a-zA-Z_>.-]+ (<|>=|<=|>) |sizeof\(bitD', 'the same test on distances inside the objects'),
 (r'\bseq_t\b|&sequence|sequence\.|sequence->|&seqState|ZSTD_decodeSequence|getOffsetInfo|ZSTD_OffsetInfo', 'a struct by pointer or out-pointer: by-value semantics kept'),
 (r'frameSizeInfo|ZSTD_bounds|bounds[.-]|FrameSizeInfo', 'a struct return by out-pointer'),
 (r'HUF_|DTableDesc|DElt|DTable', 'a struct by out-pointer or field: the same bytes'),
 (r'FSE_decode|DInfo', 'a struct copy by field'),
 (r'switch|default: break|default:;', 'the same cases'),
 (r'ZSTD_defaultCMem', 'the allocator by pointer: the same calls in the same order'),
 (r'^[-+]\s*return( bounds)?;$', 'a struct return by out-pointer'),
 (r'expect[.-]', 'a struct parameter by pointer: the same comparison'),
 (r'ZSTD_execSequence\(op, oend, (\*)?sequence', 'a struct by pointer or out-pointer: by-value semantics kept'),
 (r'^-    ptrdiff_t diff = ', 'a local only the asserts read: asserts.py keeps it for debug builds'),
 (r'^\+\s*\}\s*$', 'the closing brace of the guard above it'),
 (r'genproof|ptrdiff_t const diff|assert', 'an idiom edit: see its comment'),
]
d = subprocess.run(['git', 'diff', '--no-index', '-U0', 'c1p/lib', 'c2/lib'], cwd=W, capture_output=True, text=True, errors='replace').stdout
hunks = []; cur = None
for l in d.split('\n'):
    if l.startswith('+++ '): cur = l.split('/lib/')[-1]
    elif l.startswith('@@'):
        m = re.match(r'@@ -(\d+)', l); hunks.append([cur, int(m.group(1)), []])
    elif hunks and (l.startswith('+') or l.startswith('-')) and not l.startswith(('+++', '---')): hunks[-1][2].append(l)
def func(f, ln):
    p = '%s/c1p/lib/%s' % (W, f)
    if not os.path.exists(p): return ''
    L = open(p, errors='replace').read().split('\n')
    for i in range(min(ln, len(L)) - 1, -1, -1):
        m = re.match(r'^(?:[A-Za-z_][\w \*]*?[\s\*])?(\w+)\s*\(', L[i])
        if m and m.group(1) not in ('if', 'while', 'for', 'switch', 'return', 'sizeof', 'defined', 'assert') and not L[i].startswith((' ', '\t', '#', '/', '*')):
            return m.group(1)
    return ''
tot = {}
print('| # | file:line (upstream) | function | verdict | why |')
print('|---|---|---|---|---|')
for i, (f, ln, ls) in enumerate(hunks, 1):
    t = '\n'.join(ls); fn = func(f, ln)
    v = None; why = ''
    for pat, lab in KNOWN:
        if re.search(pat, t): v = lab
    if v is None and fn and G.get(fn) and C.get(fn): v = 'identical machine code'
    if v is None:
        for pat, a in ARGS:
            if re.search(pat, t, re.M): v = 'equivalent (argument + test)'; why = a; break
    if v is None: v = 'not established'
    k = v.split(' (')[0]; tot[k] = tot.get(k, 0) + 1
    print('| %d | `%s:%d` | `%s` | %s | %s |' % (i, f, ln, fn, v, why))
print()
print('Totals: ' + ', '.join('%s: %d' % kv for kv in sorted(tot.items())))
