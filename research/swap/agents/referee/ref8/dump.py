#!/usr/bin/env python3
"""dump one solution of a case with the K6 clause off and a K6 family forbidden. usage: dump.py OPTS CASE core..."""
import warnings; warnings.simplefilter('ignore')
import sys, json, time, itertools
import model, networkx as nx
from ortools.sat.python import cp_model
opts = json.loads(sys.argv[1]); opts['k6'] = False
cases = {d['id']: d for d in json.load(open('cases_labelled.json'))}
d = cases[sys.argv[2]]; M = model.K2Model(model.Case(d), dict(opts)); R = M.rep
core = [R.get(x, x) for x in sys.argv[3:]]
rest = [v for v in M.V if v not in core]
for extra in itertools.combinations(rest, 6 - len(core)):
    S = core + list(extra); lits = []; ok = True
    for x, y in itertools.combinations(S, 2):
        l = M.adj[M.idx[x]][M.idx[y]]
        if isinstance(l, int):
            if not l: ok = False; break
        else: lits.append(l.Not())
    if ok: M.m.AddBoolOr(lits if lits else [M.FALSE])
while True:
    s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = 200; s.parameters.num_search_workers = 2
    st = s.Solve(M.m)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE): print('no solution', st); sys.exit()
    cuts = M.lazy_cuts(s)
    if not cuts: break
    for c in cuts: M.m.AddBoolOr(c)
n = len(M.V)
G = nx.Graph()
pres = {v: (M.val(s, M.present[v]) if hasattr(M, 'present') and v in M.present else 1) for v in M.V}
for x in range(n):
    for y in range(x + 1, n):
        if M.val(s, M.adj[x][y]): G.add_edge(M.V[x], M.V[y])
print('roles:', R); print('K4 at states:', M.K4, 'tm1,tm2,tms =', M.tm1, M.tm2, M.tms)
for v in M.V:
    if v not in G: continue
    parts = ''.join(str([p for p in (0, 1, 3) if M.val(s, M.inp[v][t][p])][0]) if any(M.val(s, M.inp[v][t][p]) for p in (0,1,3)) else '-' for t in range(8))
    mvd = ''.join(str(int(bool(M.val(s, M.mv[v][t])))) for t in range(8))
    print('%-4s parts t0..t7 %s  moved %s  N=%s' % (v, parts, mvd, sorted(G[v])))
print('K6s:', [sorted(c) for c in nx.find_cliques(G) if len(c) >= 6])
print('K5s:', [sorted(c) for c in nx.find_cliques(G) if len(c) == 5])
