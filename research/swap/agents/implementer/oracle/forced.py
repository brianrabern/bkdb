#!/usr/bin/env python3
"""Forced edges in the implementer's model with the K6 clause switched off.
usage: forced.py OPTS_JSON CASE_ID...      (run from anywhere; imports ../a2/work/model.py)
For each case: is the model without 'no K6' already infeasible?  If not: which pairs of named roles are adjacent
in every solution (forced edges), and the maximal cliques of the forced graph."""
import warnings; warnings.simplefilter('ignore')
import sys, json, time, itertools
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import model, networkx as nx
from ortools.sat.python import cp_model
opts = json.loads(sys.argv[1]); opts['k6'] = False
cases = {d['id']: d for d in json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'cases_labelled.json')))}
TL = float(opts.pop('TL', 60))
def solve(M, assume=None):
    t0 = time.time()
    while True:
        s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = TL; s.parameters.num_search_workers = 1
        M.m.ClearAssumptions()
        if assume is not None: M.m.AddAssumptions(assume)
        st = s.Solve(M.m)
        if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            M.m.ClearAssumptions(); return ('UNSAT' if st == cp_model.INFEASIBLE else 'UNKNOWN'), None
        cuts = M.lazy_cuts(s)
        if not cuts:
            n = len(M.V); A = {(x, y) for x in range(n) for y in range(x + 1, n) if M.val(s, M.adj[x][y])}
            M.m.ClearAssumptions(); return 'SAT', A
        for c in cuts: M.m.AddBoolOr(c)
        if time.time() - t0 > 4 * TL: M.m.ClearAssumptions(); return 'UNKNOWN', None
for cid in sys.argv[2:]:
    t0 = time.time(); M = model.K2Model(model.Case(cases[cid]), dict(opts))
    named = [i for i, v in enumerate(M.V) if v not in M.pool]
    st, A = solve(M)
    if st != 'SAT':
        print(cid, repr(model.Case(cases[cid])), '| without K6:', st, '| %.0fs' % (time.time() - t0), flush=True); continue
    cand = {p for p in A if p[0] in named and p[1] in named}; forced = set(); unk = 0
    for (x, y) in sorted(cand):
        if (x, y) not in cand: continue
        l = M.adj[x][y]
        if isinstance(l, int):
            if l: forced.add((x, y))
            continue
        st2, A2 = solve(M, [l.Not()])
        if st2 == 'UNSAT': forced.add((x, y))
        elif st2 == 'SAT': cand &= A2 | forced | {(x, y)}; cand.discard((x, y))
        else: unk += 1
    G = nx.Graph(); G.add_nodes_from(M.V[i] for i in named); G.add_edges_from((M.V[x], M.V[y]) for x, y in forced)
    cl = sorted((sorted(c) for c in nx.find_cliques(G) if len(c) >= 5), key=lambda c: -len(c))
    print(cid, repr(model.Case(cases[cid])), '| without K6: SAT | forced edges', len(forced), '| unknown', unk, '| forced cliques >= 5:', cl, '| %.0fs' % (time.time() - t0), flush=True)
    print('     forced graph:', {v: sorted(G[v]) for v in G if G.degree(v)}, flush=True)
