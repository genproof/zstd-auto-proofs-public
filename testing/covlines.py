#!/usr/bin/env python3
"""covlines.py LCOV PATCHED_LIB UPSTREAM_LIB: of the lines of PATCHED_LIB that differ from UPSTREAM_LIB, how many are executable
in this build and how many ran; lists the ones that did not."""
import collections, difflib, os, sys
lcov, P, U = sys.argv[1:4]
cov = collections.defaultdict(dict); cur = None
for l in open(lcov, errors='replace'):
    if l.startswith('SF:'): cur = os.path.realpath(l[3:].strip())
    elif l.startswith('DA:'):
        a, b = l[3:].split(',')[:2]; cov[cur][int(a)] = max(int(b), cov[cur].get(int(a), 0))
tot = hit = 0; un = []; noncode = 0
for d, _, fs in os.walk(P):
    for f in sorted(fs):
        p = os.path.join(d, f); q = os.path.join(U, os.path.relpath(p, P))
        a = open(q, errors='replace').read().split('\n') if os.path.exists(q) else []
        b = open(p, errors='replace').read().split('\n')
        if a == b: continue
        ch = set()
        for tag, i1, i2, j1, j2 in difflib.SequenceMatcher(None, a, b, autojunk=False).get_opcodes():
            if tag != 'equal': ch.update(range(j1 + 1, j2 + 1))
        c = cov.get(os.path.realpath(p), {})
        for n in sorted(ch):
            if n in c:
                tot += 1
                if c[n]: hit += 1
                else: un.append('%s:%d: %s' % (os.path.relpath(p, P), n, b[n - 1].strip()[:90]))
            else: noncode += 1
print('patched lines with code: %d, ran: %d, never ran: %d (changed lines with no code of their own: %d)' % (tot, hit, tot - hit, noncode))
for u in un: print(u)
