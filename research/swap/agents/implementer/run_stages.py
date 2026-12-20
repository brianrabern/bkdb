#!/usr/bin/env python3
"""One command to re-run everything:  python3 -W ignore run_stages.py
   Stage 1 (enumeration) -> cases_labelled.json
   Stage 2 (base facts)  -> every case
   Stage 3a (+ departed originals, + naming of later members of the clubs of a and b) -> cases left by stage 2
   Stage 3b (+ no sigma-lowering exchange, + virtual moves)                          -> cases left by stage 3a
   writes results.json and results_table.md"""
import warnings; warnings.simplefilter('ignore')
import json, sys, time, subprocess, model

subprocess.run([sys.executable, 'stage1_enum.py'], check=True, stdout=subprocess.DEVNULL)
cases = json.load(open('cases_labelled.json'))
STAGES = [('2', {}, 60),
          ('3a', dict(poolH=3, poolL=4), 300),
          ('3b', dict(poolH=3, poolL=4, exch=True, vm=1), 900)]
res = {d['id']: dict(id=d['id'], pattern=d['pattern'], j=d['j'], a_to=d['a_to'], b_to=d['b_to'], co=d['co'],
                     verdict=None, stage=None, runs=[]) for d in cases}
todo = [d for d in cases]
t00 = time.time()
for name, opts, tl in STAGES:
    nxt = []
    for d in todo:
        r = model.run_case(d, opts=opts, time_limit=tl)
        e = res[d['id']]
        e['runs'].append(dict(stage=name, verdict=r['verdict'], build_s=r['build_s'], solve_s=r['solve_s']))
        e['verdict'], e['stage'] = r['verdict'], name
        if r['verdict'] != 'UNSAT':
            e['candidate'] = r['candidate']
            nxt.append(d)
        else:
            e.pop('candidate', None)
        print('stage %-2s %-8s %-45s %-7s %.1fs' % (name, r['id'], r['case'], r['verdict'], r['build_s'] + r['solve_s']), flush=True)
        json.dump(list(res.values()), open('results.json', 'w'))
    print('--- after stage %s: %d cases not refuted (%.0fs elapsed)' % (name, len(nxt), time.time() - t00), flush=True)
    todo = nxt
with open('results_table.md', 'w') as f:
    f.write('| case | pattern | j | a to | b to | coincidences | verdict | refuted at stage | time (s), per stage run |\n|---|---|---|---|---|---|---|---|---|\n')
    for e in res.values():
        co = ' '.join('%s=%s' % tuple(c) for c in e['co']) or '-'
        tm = ', '.join('%s: %.1f' % (r['stage'], r['build_s'] + r['solve_s']) for r in e['runs'])
        f.write('| %s | %s | %d | %d | %d | %s | %s | %s | %s |\n' % (e['id'], e['pattern'], e['j'], e['a_to'], e['b_to'], co,
                {'UNSAT': 'refuted', 'SAT': 'NOT refuted (candidate)', 'UNKNOWN': 'no verdict'}[e['verdict']],
                e['stage'] if e['verdict'] == 'UNSAT' else '-', tm))
