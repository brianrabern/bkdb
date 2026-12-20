#!/usr/bin/env python3
"""Referee test: cases where the hand proof (K2_HAND 3b/3c) claims a contradiction WITHOUT using omega<=5.
With the K6 clause off, is the implementer's model infeasible?  usage: nok6.py OPTS_JSON CASE_ID..."""
import warnings; warnings.simplefilter('ignore')
import sys, json, time
import model
from ortools.sat.python import cp_model
opts = json.loads(sys.argv[1]); opts['k6'] = False
TL = float(opts.pop('TL', 120))
cases = {d['id']: d for d in json.load(open('cases_labelled.json'))}
def solve(M):
    t0 = time.time()
    while True:
        s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = TL; s.parameters.num_search_workers = 2
        st = s.Solve(M.m)
        if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            return 'UNSAT' if st == cp_model.INFEASIBLE else 'UNKNOWN'
        cuts = M.lazy_cuts(s)
        if not cuts: return 'SAT'
        for c in cuts: M.m.AddBoolOr(c)
        if time.time() - t0 > 3 * TL: return 'UNKNOWN'
for cid in sys.argv[2:]:
    t0 = time.time(); M = model.K2Model(model.Case(cases[cid]), dict(opts))
    print(cid, repr(model.Case(cases[cid])), '| no K6 clause:', solve(M), '| %.0fs' % (time.time() - t0), flush=True)
