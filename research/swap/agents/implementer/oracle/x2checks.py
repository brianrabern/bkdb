#!/usr/bin/env python3
"""Consistency tests of the X2 tools of docs/archive/K2_HAND.md in the implementer's model (stage 2 facts, K6 clause off),
pattern II with j = 2.  F6: b ~ e3, b ~ g1(=r), b not~ g2 must be infeasible (same for a).
S': with g2 ~ a and e3 ~ a assumed, each edge of {a,b} + {e1,e3,g1,g2} must be forced.
usage: x2checks.py [k/n]"""
import warnings; warnings.simplefilter('ignore')
import sys, os, json, time, itertools
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import model
from ortools.sat.python import cp_model
cases = [d for d in json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'cases_labelled.json'))) if d['j'] == 2 and d['pattern'] == 'II']
if len(sys.argv) > 1:
    k, n = map(int, sys.argv[1].split('/')); cases = cases[k::n]
def solve(M, assume):
    while True:
        s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = 40; s.parameters.num_search_workers = 1
        M.m.ClearAssumptions(); M.m.AddAssumptions(assume)
        st = s.Solve(M.m)
        if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            M.m.ClearAssumptions(); return 'UNSAT' if st == cp_model.INFEASIBLE else 'UNKNOWN'
        cuts = M.lazy_cuts(s)
        if not cuts: M.m.ClearAssumptions(); return 'SAT'
        for c in cuts: M.m.AddBoolOr(c)
tot = {}
def lit(M, x, y):
    return M.adj[M.idx[M.rep.get(x, x)]][M.idx[M.rep.get(y, y)]]
def run(M, pos, neg):
    """is (all pos edges present, all neg edges absent) satisfiable?  constants handled"""
    A = []
    for x, y in pos:
        l = lit(M, x, y)
        if isinstance(l, int):
            if not l: return 'UNSAT'
        else: A.append(l)
    for x, y in neg:
        l = lit(M, x, y)
        if isinstance(l, int):
            if l: return 'UNSAT'
        else: A.append(l.Not())
    return solve(M, A)
for d in cases:
    t0 = time.time(); M = model.K2Model(model.Case(d), dict(k6=False)); out = []
    same = lambda x, y: M.rep.get(x, x) == M.rep.get(y, y)
    for z in ('a', 'b'):
        if any(same(z, v) for v in ('e3', 'g1', 'g2')): out.append('F6%s:n/a' % z); continue
        r = run(M, [(z, 'e3'), (z, 'g1')], [(z, 'g2')]); out.append('F6%s:%s' % (z, 'ok' if r == 'UNSAT' else r))
        tot['F6 ' + ('ok' if r == 'UNSAT' else r)] = tot.get('F6 ' + ('ok' if r == 'UNSAT' else r), 0) + 1
    S6 = ['a', 'b', 'e1', 'e3', 'g1', 'g2']
    if len({M.rep.get(v, v) for v in S6}) == 6:
        hyp = [('g2', 'a'), ('e3', 'a')]
        if run(M, hyp, []) != 'SAT': out.append("S':hypothesis infeasible"); tot["S' empty"] = tot.get("S' empty", 0) + 1
        else:
            bad = [(x, y) for x, y in itertools.combinations(S6, 2) if run(M, hyp, [(x, y)]) != 'UNSAT']
            out.append("S':" + ('forced' if not bad else 'NOT FORCED %s' % bad)); k = "S' forced" if not bad else "S' NOT FORCED"; tot[k] = tot.get(k, 0) + 1
    else: out.append("S':n/a")
    print(d['id'], repr(model.Case(d)), '|', ' '.join(out), '| %.0fs' % (time.time() - t0), flush=True)
print('TOTAL', tot, flush=True)
