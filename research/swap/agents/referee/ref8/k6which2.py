#!/usr/bin/env python3
"""Referee test, patterns I and III: forbid every K6 that contains the core the hand proof (K2_HAND 2, 3, 3a,
appendix A) predicts for the case; K6 clause otherwise off; expect UNSAT.  usage: k6which2.py OPTS_JSON CASE_ID..."""
import warnings; warnings.simplefilter('ignore')
import sys, json, time, itertools
import model
from ortools.sat.python import cp_model
opts = json.loads(sys.argv[1]); opts['k6'] = False
TL = float(opts.pop('TL', 150))
cases = {d['id']: d for d in json.load(open('cases_labelled.json'))}
def solve(M):
    t0 = time.time()
    while True:
        s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = TL; s.parameters.num_search_workers = 2
        st = s.Solve(M.m)
        if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            return ('UNSAT' if st == cp_model.INFEASIBLE else 'UNKNOWN'), None
        cuts = M.lazy_cuts(s)
        if not cuts: return 'SAT', s
        for c in cuts: M.m.AddBoolOr(c)
        if time.time() - t0 > 3 * TL: return 'UNKNOWN', None
def forbid(M, S):
    lits = []
    for x, y in itertools.combinations(S, 2):
        l = M.adj[M.idx[x]][M.idx[y]]
        if isinstance(l, int):
            if not l: return 0
        else: lits.append(l.Not())
    M.m.AddBoolOr(lits if lits else [M.FALSE]); return 1
def family(M, core):
    core = list(dict.fromkeys(core)); rest = [v for v in M.V if v not in core]; n = 0
    for extra in itertools.combinations(rest, 6 - len(core)):
        n += forbid(M, core + list(extra))
    return (tuple(core), n)
for cid in sys.argv[2:]:
    d = cases[cid]; t0 = time.time(); M = model.K2Model(model.Case(d), dict(opts)); R = M.rep
    pat, j, ex = d['pattern'], d['j'], (d['a_to'], d['b_to'])
    done = []
    if pat == 'III':
        done.append(family(M, ['e1', 'e2', 'e3', 'b']))
        if j == 1 and R['w1'] == 'b': done.append(family(M, ['b', 'e2', 'e3', R['g1'], R['g2']]))
    elif pat == 'I':
        if ex in ((1, 1), (0, 0)): done.append(family(M, ['e1', 'e2', 'a', 'b']))
        elif ex == (0, 1) and j == 1: done.append(family(M, ['a', 'e1', 'e2', R['g1'], R['g2']]))
        elif ex == (0, 1) and j == 2: done.append(family(M, ['e1', 'e2', 'b', R['g2']]))
        elif ex == (1, 0) and j == 1: done.append(family(M, ['e1', 'e2', 'a', R['w1']]))
        elif ex == (1, 0) and j == 2: done.append(family(M, ['e1', 'e2', 'a', 'b', R['g2']]))
    st, s = solve(M)
    print(cid, repr(model.Case(d)), '| forbidden K6 families:', done, '|', st, '| %.0fs' % (time.time() - t0), flush=True)
    if st == 'SAT':
        n = len(M.V); E = [(M.V[x], M.V[y]) for x in range(n) for y in range(x + 1, n) if M.val(s, M.adj[x][y])]
        print('   edges:', E, flush=True)
