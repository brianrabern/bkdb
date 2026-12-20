#!/usr/bin/env python3
"""Run every case of cases_labelled.json through model.py.  usage: run_all.py OUT.json [time_limit] [opts-json] [ids...]"""
import warnings; warnings.simplefilter('ignore')
import json, sys, time, model
out = sys.argv[1]
tl = float(sys.argv[2]) if len(sys.argv) > 2 else 60
opts = json.loads(sys.argv[3]) if len(sys.argv) > 3 else None
sel = sys.argv[4:]
cases = json.load(open('cases_labelled.json'))
res = []
t0 = time.time()
for d in cases:
    if sel and d['id'] not in sel:
        continue
    r = model.run_case(d, opts=opts, time_limit=tl)
    res.append(r)
    print('%-8s %-45s %-8s build %.1fs solve %.1fs' % (r['id'], r['case'], r['verdict'], r['build_s'], r['solve_s']), flush=True)
    json.dump(res, open(out, 'w'))
import collections
c = collections.Counter((r['id'].split('-')[0], r['verdict']) for r in res)
print(dict(c), 'total time %.0fs' % (time.time() - t0))
