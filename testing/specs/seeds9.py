#!/usr/bin/env python3
"""seeds9.py TREE N MAX HARNESS...: the first N seeds of each harness that pass every gp_assume natively, cheapest first among
those found in MAX seeds.  One line per harness: name seed seed ...  The native binaries are those run.py built."""
import os, re, subprocess, sys, time
W = os.environ['WORK_DIR']; tree, N, MAX = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
b = W + '/trees/%s/build' % tree
def find(h):
    for r, d, f in os.walk(b):
        if h in f and os.access(os.path.join(r, h), os.X_OK): return os.path.join(r, h)
for h in sys.argv[4:]:
    exe = find(h); good = []
    if not exe: print(h, 'NO BINARY', flush=True); continue
    for s in range(1, MAX + 1):
        t0 = time.time()
        o = subprocess.run([exe, '1', str(s), '0', '20'], capture_output=True, text=True, errors='replace').stdout
        m = re.search(r'completed (\d+)', o)
        if m and m.group(1) == '1': good.append((time.time() - t0, s))
        if len(good) >= 4 * N: break
    good.sort()
    print(h, ' '.join(str(s) for _, s in good[:N]), flush=True)
