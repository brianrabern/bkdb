"""Static test of the 'last unlock' configuration for type A refills (fork B, 2026-12-16).

Active C5 D' = c0..c4 (c0 the arrival).  A *locked refiller* for c_i is a K3-club vertex x_i of a 3-part whose
P3-neighbourhood is {c_i, a, b} with a, b off D' and of P3-degree 1 (necessary for a, b to be the two ends of a
leftover path; that they lie in ONE component is not encoded, so the hypothesis is relaxed and UNSAT stays sound).
If c_i now leaves P3, x_i is a ready type A refiller.  Exit rule R-U: never let such a c_i leave if another unmoved
vertex of D' can.  R-U fails at D' only if every unmoved c_i (i = 1..4) has a locked refiller: hypothesis ALL.

usage: python3 unlock.py [WHICH=1 | all] [M=44] [ROUNDS=12] [TL=120] [STRONG=1]
Facts used: research/static/static.py (F1-F6, Lemma 6(a), level-1 states, naming required) + K6 + d1-AT catalogue.
With naming required, UNSAT is a proof only if M >= 5 + 30 + (refillers, mates, ends)."""
import sys, os, json, time, itertools
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', '..', 'static'))
import static, cegar
from ortools.sat.python import cp_model
a = dict(x.split('=') for x in sys.argv[1:])
M = int(a.get('M', 44)); L = 5; which = a.get('WHICH', '1')
slots = [1, 2, 3, 4] if which == 'all' else [int(which)]
m, X = static.build(M=M, L=L, LEVEL=1, opts=('hard', 'l6a'))
E, Bp, U, d0 = X['E'], X['Bp'], X['U'], X['d0']; V = range(M); C = list(range(L)); NF = L + 3
def AND(*ls):
    b = m.NewBoolVar(''); m.AddBoolAnd(list(ls)).OnlyEnforceIf(b); m.AddBoolOr([l.Not() for l in ls]).OnlyEnforceIf(b.Not()); return b
for n, i in enumerate(slots):
    x = NF + n
    m.Add(Bp[x, 2] == 0); m.Add(d0[x, 2] == 3); m.Add(U[x, 2] == 0)
    for j in C: m.Add(E[x, j] == (1 if j == i else 0))
    for k in V:
        if k == x or k in C: continue
        m.Add(d0[k, 2] == 1).OnlyEnforceIf(AND(E[x, k], Bp[k, 2]))            # a, b: ends of path components
    if a.get('STRONG'):          # S3F: a refiller has degree 9; path-club leftover: its two ends are not adjacent
        m.Add(sum(d0[x, p] for p in range(3)) == 9)
        ends = {k: AND(E[x, k], Bp[k, 2]) for k in V if k != x and k not in C}
        for k, k2 in itertools.combinations(ends, 2): m.AddBoolOr([ends[k].Not(), ends[k2].Not(), E[k, k2].Not()])
    for p in (0, 1):                                                           # x is in a K3 full component of its part
        m.Add(d0[x, p] == 2).OnlyEnforceIf(Bp[x, p]); m.Add(U[x, p] == 0).OnlyEnforceIf(Bp[x, p])
        mates = {}
        for k in V:
            if k == x or k in C: continue
            mates[k] = AND(Bp[x, p], E[x, k], Bp[k, p])
            m.Add(d0[k, p] == 2).OnlyEnforceIf(mates[k]); m.Add(U[k, p] == 0).OnlyEnforceIf(mates[k])
        for k, k2 in itertools.combinations(mates, 2): m.AddBoolOr([mates[k].Not(), mates[k2].Not(), E[k, k2]])
t0 = time.time(); ng = 0
for rnd in range(int(a.get('ROUNDS', 12))):
    s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = float(a.get('TL', 120)); s.parameters.num_workers = 1
    r = s.Solve(m); name = s.StatusName(r)
    if name not in ('OPTIMAL', 'FEASIBLE'): print('round', rnd, name, 'nogoods', ng, f'{time.time()-t0:.0f}s', flush=True); break
    w = dict(part=[next(p for p in range(3) if s.Value(Bp[i, p])) for i in V],
             edges=[(i, k) for i in V for k in range(i + 1, M) if s.Value(E[i, k])],
             U=[[s.Value(U[i, p]) for p in range(3)] for i in V], L=L, T0=X['T0'])
    bad = cegar.bad_sets(w)
    print('round', rnd, 'SAT; reducible/K6 sets:', len(bad), 'nogoods', ng, f'{time.time()-t0:.0f}s', flush=True)
    if not bad:
        json.dump(w, open(os.path.join(HERE, f'unlock_{which}{"_strong" if a.get("STRONG") else ""}_clean.json'), 'w')); print('CLEAN witness written'); break
    es = set(map(tuple, w['edges']))
    for S in bad:
        m.AddBoolOr([E[i, k].Not() if (i, k) in es else E[i, k] for i, k in itertools.combinations(sorted(S), 2)]); ng += 1
