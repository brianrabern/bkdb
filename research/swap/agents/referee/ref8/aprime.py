#!/usr/bin/env python3
"""Appendix A-prime cases (II, j=1, w1=b): forbid every K6 containing {b,e1,e3,g1,g2}; K6 clause off; stage 3b facts."""
import warnings; warnings.simplefilter('ignore')
import sys, json, itertools, time
import model
from ortools.sat.python import cp_model
cases = {d['id']: d for d in json.load(open('cases_labelled.json'))}
for cid in sys.argv[1:]:
    t0 = time.time(); d = cases[cid]; M = model.K2Model(model.Case(d), dict(poolH=3, poolL=4, exch=True, vm=1, k6=False)); R = M.rep
    core = ['b', 'e1', 'e3', R['g1'], R['g2']]; n = 0
    for x in [v for v in M.V if v not in core]:
        S = core + [x]; lits = []; ok = True
        for u, v in itertools.combinations(S, 2):
            l = M.adj[M.idx[u]][M.idx[v]]
            if isinstance(l, int):
                if not l: ok = False; break
            else: lits.append(l.Not())
        if ok: M.m.AddBoolOr(lits if lits else [M.FALSE]); n += 1
    while True:
        s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = 300; s.parameters.num_search_workers = 2
        st = s.Solve(M.m)
        if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE): r = 'UNSAT' if st == cp_model.INFEASIBLE else 'UNKNOWN'; break
        cuts = M.lazy_cuts(s)
        if not cuts: r = 'SAT'; break
        for c in cuts: M.m.AddBoolOr(c)
    print(cid, repr(model.Case(d)), '| forbidden', n, 'K6s on', core, '|', r, '| %.0fs' % (time.time() - t0), flush=True)
