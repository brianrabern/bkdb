#!/usr/bin/env python3
"""III-109 with the lineage fact the model lacks: if g2 (the earlier arrival of R at m1) is not in R's part at
T1, the departed original of R left when g2 arrived, i.e. it is still in R's part (unmoved) at T1.
K6 clause off, all K6 containing {e1,e2,e3,b} forbidden.  Expect UNSAT if K2_HAND 3 / 3a is right."""
import warnings; warnings.simplefilter('ignore')
import sys, json, itertools
import model
from ortools.sat.python import cp_model
cases = {d['id']: d for d in json.load(open('cases_labelled.json'))}
for cid in sys.argv[1:]:
    d = cases[cid]; M = model.K2Model(model.Case(d), dict(poolH=3, poolL=4, k6=False)); R = M.rep
    assert d['pattern'] == 'III' and d['j'] == 1
    g2 = R['g2']; pR = M.pR
    g2in = M.inp[g2][1][pR]                      # g2 in R's part at T1
    for x, dl in M.do[M.tm1].items():
        f = M.floats[x]
        M.imp([dl, M.neg(g2in)], f['pe'][0][pR])   # departed original still in R's part in epoch 0
        M.imp([dl, M.neg(g2in)], M.neg(M.mv[x][1]))
    core = ['e1', 'e2', 'e3', 'b']; rest = [v for v in M.V if v not in core]
    for extra in itertools.combinations(rest, 2):
        S = core + list(extra); lits = []; ok = True
        for x, y in itertools.combinations(S, 2):
            l = M.adj[M.idx[x]][M.idx[y]]
            if isinstance(l, int):
                if not l: ok = False; break
            else: lits.append(l.Not())
        if ok: M.m.AddBoolOr(lits if lits else [M.FALSE])
    while True:
        s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = 300; s.parameters.num_search_workers = 2
        st = s.Solve(M.m)
        if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE): print(cid, 'UNSAT' if st == cp_model.INFEASIBLE else 'UNKNOWN'); break
        cuts = M.lazy_cuts(s)
        if not cuts:
            print(cid, 'SAT')
            n = len(M.V)
            for v in M.V:
                N = [M.V[y] for y in range(n) if y != M.idx[v] and M.val(s, M.adj[min(M.idx[v], y)][max(M.idx[v], y)])]
                if not N: continue
                parts = ''.join(str([p for p in (0, 1, 3) if M.val(s, M.inp[v][t][p])][0]) if any(M.val(s, M.inp[v][t][p]) for p in (0, 1, 3)) else '-' for t in range(8))
                print('  %-4s parts %s moved %s N=%s' % (v, parts, ''.join(str(int(bool(M.val(s, M.mv[v][t])))) for t in range(8)), N))
            break
        for c in cuts: M.m.AddBoolOr(c)
