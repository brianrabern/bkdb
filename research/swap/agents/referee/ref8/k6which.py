#!/usr/bin/env python3
"""Referee test of the SPECIFIC K6s claimed by docs/archive/K2_HAND.md 3b/3c.
K6 clause off; forbid the cliques the hand proof names for the case; expect UNSAT.
A SAT answer means: the model has a solution in which none of the named K6s is present (hand proof wrong,
or the model lacks a fact the hand proof uses).  usage: k6which.py OPTS_JSON CASE_ID..."""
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
    S = list(dict.fromkeys(S))
    if len(S) < 6: return 'degenerate %s' % S
    lits = []
    for x, y in itertools.combinations(S, 2):
        l = M.adj[M.idx[x]][M.idx[y]]
        if isinstance(l, int):
            if not l: return 'const non-edge'
        else: lits.append(l.Not())
    M.m.AddBoolOr(lits if lits else [M.FALSE]); return 'ok'
for cid in sys.argv[2:]:
    d = cases[cid]; t0 = time.time(); M = model.K2Model(model.Case(d), dict(opts)); R = M.rep
    pat, j, al, be = d['pattern'], d['j'], d['a_to'], d['b_to']
    named = list(M.V)
    done = []
    assert pat == 'II'
    Rm1, Rm2, Sms = M.K4[M.tm1], M.K4[M.tm2], M.K4[M.tms]
    Srest = [x for x in Sms if x != 'e2']
    ex = (al, be)
    if j == 1:
        if R['w1'] == 'b':
            print(cid, repr(model.Case(d)), '| skipped (appendix A-prime case)', flush=True); continue
        if ex != (0, 0):
            done.append(('LemmaS {e1,e2}+R(m2)', forbid(M, ['e1', 'e2'] + Rm2)))
        if ex == (1, 1) and 'a' in Srest: done.append(('{e1,e2,b}+S-e2', forbid(M, ['e1', 'e2', 'b'] + Srest)))
        if ex in ((0, 1), (1, 1)):
            n = 0
            for g in (R['g1'], R['g2']):
                for x, y in itertools.combinations([v for v in named if v not in ('e1', 'e3', g, R['w1'])], 2):
                    if forbid(M, ['e1', 'e3', g, R['w1'], x, y]) == 'ok': n += 1
            done.append(('LemmaX family', n))
    else:
        done.append(('F6 Z+R(m1)', forbid(M, ['a', 'b'] + Rm1)))
        if ex in ((1, 0), (1, 1)) and 'a' in Srest: done.append(('{e1,e2,b}+S-e2', forbid(M, ['e1', 'e2', 'b'] + Srest)))
        if ex == (1, 1):
            n = 0
            for x in [v for v in named if v not in ('e1', 'e3', R['g1'], R['w1'], R['w2'])]:
                if forbid(M, ['e1', 'e3', R['g1'], R['w1'], R['w2'], x]) == 'ok': n += 1
            done.append(('LemmaX2 family', n))
    st, s = solve(M)
    print(cid, repr(model.Case(d)), '| forbidden:', done, '|', st, '| %.0fs' % (time.time() - t0), flush=True)
    if st == 'SAT':
        n = len(M.V); E = [(M.V[x], M.V[y]) for x in range(n) for y in range(x + 1, n) if M.val(s, M.adj[x][y])]
        print('   edges:', E, flush=True)
