#!/usr/bin/env python3
"""run.py RUNS JOBS TREE...: qp's own native build and runs (class Native) on scratch trees; one line per harness to results/TREE.txt"""
import importlib.machinery, importlib.util, os, sys, concurrent.futures as cf, time
W = os.environ['WORK_DIR']; R = os.environ['REPO']
ld = importlib.machinery.SourceFileLoader('qp', R + '/quickproof/tools/qp')
sp = importlib.util.spec_from_loader('qp', ld); qp = importlib.util.module_from_spec(sp); ld.exec_module(qp)
runs, jobs = int(sys.argv[1]), int(sys.argv[2]); trees = sys.argv[3:]
os.makedirs(W + '/results', exist_ok=True)
for name in trees:
    t = W + '/trees/' + name; t0 = time.time()
    n = qp.Native(t); objs, err = n.lib_objs()
    out = open('%s/results/%s-%d.txt' % (W, name, runs), 'w', buffering=1)
    if objs is None: print('library build failed:', err[-400:], file=out); print(name, 'LIBRARY FAILED', flush=True); continue
    hs = sorted(f[:-2] for f in os.listdir(t + '/harness') if f.endswith('.c')); hs = [h for h in hs if not os.environ.get('HS') or h in os.environ['HS'].split()]
    n.env_o(hs[0])
    def one(h):
        ho = n.harness_obj(h); exe = os.path.join(n.b, h)
        if not ho or not n.link(ho, objs, exe, h): return h, 'build failed', 0
        s = time.time()
        try: r = n.run(exe, runs, wall=1500)
        except Exception as e: return h, 'ERROR ' + str(e)[:80], time.time() - s
        res = r['note'] or ('ok (%d runs)' % r['runs'] if r['failed'] == 0 else
                            'FAILED %d/%d, first: seed %s (%s)' % (r['failed'], r['runs'], r['seeds'][0][0], r['seeds'][0][1][:60]) if r['seeds'] else 'FAILED %d/%d' % (r['failed'], r['runs']))
        return h, res, time.time() - s
    with cf.ThreadPoolExecutor(jobs) as e:
        for h, res, dt in e.map(one, hs): print('%-22s %-58s %6.0fs' % (h, res, dt), file=out)
    print('%s done in %.0fs' % (name, time.time() - t0), flush=True)
