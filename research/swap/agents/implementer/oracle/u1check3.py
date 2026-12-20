#!/usr/bin/env python3
"""Consistency test of (U1): X2 (j = 2), first mate e adjacent to the middle arrival w1.  Claim: the six club
members H = {e, g2, n, g1, w1, w2} are a clique, or {e, v} + {n, g1, w1, w2} is.  Test: stage 2 facts, K6 clause
off, plus e ~ w1, plus a non-edge in each of the two sets: must be infeasible.   usage: u1check.py PATTERN [k/n]"""
import warnings; warnings.simplefilter('ignore')
import sys, os, json, time, itertools
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import model
from ortools.sat.python import cp_model
pat = sys.argv[1]; MID = sys.argv[3] if len(sys.argv) > 3 else 'w1'
cases = [d for d in json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'cases_labelled.json'))) if d['j'] == 2 and d['pattern'] == pat]
if len(sys.argv) > 2 and '/' in sys.argv[2]:
    k, n = map(int, sys.argv[2].split('/')); cases = cases[k::n]
E, N, V = {'I': ('e1', 'e2', 'b'), 'II': ('e1', 'e3', 'e2'), 'III': ('e2', 'e3', 'e1')}[pat]
tot = {}
for d in cases:
    t0 = time.time(); M = model.K2Model(model.Case(d), dict(k6=False, vm=1)); R = lambda x: M.rep.get(x, x)
    lit = lambda x, y: M.adj[M.idx[R(x)]][M.idx[R(y)]]
    H = [E, 'g2', N, 'g1', 'w1', 'w2']; J = [E, V, N, 'g1', 'w1', 'w2']
    res = None
    lg = lit('g2', MID)
    if isinstance(lg, int):
        if not lg: res = 'g2 not adjacent to the middle arrival by the case'
    else: M.m.Add(lg == 1)
    l = lit(E, MID)
    if isinstance(l, int):
        if not l: res = 'e not adjacent to w1 by the case'
    else: M.m.Add(l == 1)
    if res is None:
        for S in (H, J):
            if len({R(x) for x in S}) < 6: res = 'roles coincide in %s' % S; break
            non = []
            for x, y in itertools.combinations(S, 2):
                l = lit(x, y)
                if isinstance(l, int):
                    if not l: non = None; break
                else: non.append(l.Not())
            if non is not None: M.m.AddBoolOr(non)          # some edge of S is missing
    if res is None:
        while True:
            s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = 60; s.parameters.num_search_workers = 1
            st = s.Solve(M.m)
            if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE): res = 'ok (infeasible)' if st == cp_model.INFEASIBLE else 'unknown'; break
            cuts = M.lazy_cuts(s)
            if not cuts: res = 'COUNTEREXAMPLE CANDIDATE'; break
            for c in cuts: M.m.AddBoolOr(c)
    tot[res.split(' in ')[0]] = tot.get(res.split(' in ')[0], 0) + 1
    print(d['id'], repr(model.Case(d)), '|', res, '| %.0fs' % (time.time() - t0), flush=True)
print('TOTAL', pat, tot, flush=True)
