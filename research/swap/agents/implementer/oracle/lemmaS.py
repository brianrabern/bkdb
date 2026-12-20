#!/usr/bin/env python3
"""Machine check of Lemma S in the implementer's model (stage 2 facts, 'no K6' switched off):
for every case with j = 1, add "g2 is unmoved at m2" and ask whether each of the 15 edges of
(K2 component the second mate enters) + (its sending K4) is forced.   usage: lemmaS.py PATTERN [k/n]"""
import warnings; warnings.simplefilter('ignore')
import sys, json, time, itertools
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import model
from ortools.sat.python import cp_model
cases = [d for d in json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'cases_labelled.json'))) if d['j'] == 1 and d['pattern'] == sys.argv[1]]
if len(sys.argv) > 2:
    k, n = map(int, sys.argv[2].split('/')); cases = cases[k::n]
TL = 60
def solve(M, assume=None):
    t0 = time.time()
    while True:
        s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = TL; s.parameters.num_search_workers = 1
        M.m.ClearAssumptions()
        if assume is not None: M.m.AddAssumptions(assume)
        st = s.Solve(M.m)
        if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            M.m.ClearAssumptions(); return 'UNSAT' if st == cp_model.INFEASIBLE else 'UNKNOWN'
        cuts = M.lazy_cuts(s)
        if not cuts: M.m.ClearAssumptions(); return 'SAT'
        for c in cuts: M.m.AddBoolOr(c)
        if time.time() - t0 > 4 * TL: M.m.ClearAssumptions(); return 'UNKNOWN'
tot = dict(empty=0, forced=0, notforced=0, unknown=0)
for d in cases:
    t0 = time.time(); M = model.K2Model(model.Case(d), dict(k6=False)); R = M.rep
    g2 = R['g2']; fl = M.mv[g2][M.tm2]
    if isinstance(fl, int):
        if fl: print(d['id'], repr(model.Case(d)), '| g2 is moved at m2 by the case: Lemma S does not apply', flush=True); tot['empty'] += 1; continue
    else: M.m.Add(fl == 0)
    st = solve(M)
    if st != 'SAT':
        print(d['id'], repr(model.Case(d)), '| with g2 unmoved at m2, no K6 clause:', st, flush=True); tot['empty' if st == 'UNSAT' else 'unknown'] += 1; continue
    D2 = ['e1', 'b'] if d['pattern'] == 'I' else ['e1', 'e2']
    S6 = D2 + [R[x] for x in M.K4[M.tm2]] if False else D2 + list(M.K4[M.tm2])
    assert len(set(S6)) == 6, S6
    res = {}
    for x, y in itertools.combinations(S6, 2):
        l = M.adj[M.idx[x]][M.idx[y]]
        res[x, y] = ('const' if l else 'CONST-NONEDGE') if isinstance(l, int) else {'UNSAT': 'forced', 'SAT': 'NOT FORCED', 'UNKNOWN': 'unknown'}[solve(M, [l.Not()])]
    bad = {k: v for k, v in res.items() if v not in ('const', 'forced')}
    tot['forced' if not bad else ('unknown' if all(v == 'unknown' for v in bad.values()) else 'notforced')] += 1
    print(d['id'], repr(model.Case(d)), '| K6 on', S6, 'FORCED' if not bad else 'not forced: %s' % bad, '| %.0fs' % (time.time() - t0), flush=True)
print('TOTAL', sys.argv[1:], tot, flush=True)
