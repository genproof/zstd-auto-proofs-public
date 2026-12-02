#!/usr/bin/env python3
"""mutdirect.py TEST NAME...: plant the named mutants of mutants.py in C2, one at a time, and run a directed test (inplace or edges)
against C1.  A mutant the two-sided campaigns did not see must show here, or be argued equivalent."""
import os, re, shutil, subprocess, sys
W = os.environ['WORK_DIR']; H = W + '/tools'; TEST = sys.argv[1]; NAMES = sys.argv[2:]
src = open(H + '/mutants.py').read()
ns = {}
exec(src[src.index('D = '):src.index("TAG = os.environ")].replace("H + '/fixes.json'", repr(H + '/fixes.json')), {'json': __import__('json')}, ns)
muts = {m[0]: (m[1] if len(m) == 2 else [(m[1], m[2], m[3])]) for m in ns['muts'] if len(m) in (2, 4)}
for name in NAMES:
    t = '%s/mt/d%s' % (W, TEST); shutil.rmtree(t, ignore_errors=True); os.makedirs(t); shutil.copytree(W + '/c2/lib', t + '/lib')
    for f, o, n in muts[name]:
        p = '%s/lib/%s' % (t, f); s = open(p, errors='surrogateescape').read()
        assert s.count(o) >= 1, (name, o[:60])
        open(p, 'w', errors='surrogateescape').write(s.replace(o, n))
    r = subprocess.run([H + '/fixcheck/%s.sh' % TEST, W + '/c1p/lib', t + '/lib', W + '/tmp/dir-' + TEST], capture_output=True, text=True, errors='replace', env=dict(os.environ, LINES_MAX='4'))
    print('%-40s %s %s' % (name, 'DETECTED' if r.returncode else 'not detected', ' | '.join(r.stdout.splitlines()[1:3])[:90]), flush=True)
