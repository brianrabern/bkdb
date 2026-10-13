"""Exact f-choosability by 2QBF CEGAR (SAT over list assignments vs. colourings).
Palette bound: if G is not f-choosable then some bad assignment uses fewer than |V(G)| colours in total
(Kierstead's pot lemma; also the bound used in Rabern's WebGraphs IsFChoosable), so P = n-1 is exact
(P = max(n-1, max f) to be safe)."""
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

def colour_from_lists(G, L):
    """Return a proper colouring from lists L, or None.  (Independent of the CEGAR solver: plain SAT.)"""
    q = IDPool(); T = Cadical153(); y = lambda v, c: q.id((v, c))
    for v in G: T.add_clause([y(v, c) for c in L[v]])
    for u, w in G.edges():
        for c in set(L[u]) & set(L[w]): T.add_clause([-y(u, c), -y(w, c)])
    if not T.solve(): T.delete(); return None
    M = set(x for x in T.get_model() if x > 0); T.delete()
    return {v: next(c for c in L[v] if y(v, c) in M) for v in G}

def choosable(G, f, maxit=200000):
    """Returns ('choosable', iters) | ('not', L) | ('budget', iters)."""
    V = sorted(G); n = len(V); P = max(n - 1, max(f.values()))
    pool = IDPool(); S = Cadical153(); l = lambda v, c: pool.id(('l', v, c))
    for v in V:
        for cl in CardEnc.equals([l(v, c) for c in range(P)], f[v], vpool=pool, encoding=EncType.seqcounter).clauses: S.add_clause(cl)
    v0 = max(V, key=lambda v: f[v])                       # palette symmetry: largest list is {0..f-1}
    for c in range(P): S.add_clause([l(v0, c)] if c < f[v0] else [-l(v0, c)])
    # one incremental colouring solver: y(v,c) for every palette colour; lists are imposed by assumptions
    q = IDPool(); T = Cadical153(); y = lambda v, c: q.id((v, c))
    for v in V: T.add_clause([y(v, c) for c in range(P)])
    for u, w in G.edges():
        for c in range(P): T.add_clause([-y(u, c), -y(w, c)])
    for it in range(1, maxit + 1):
        if not S.solve(): S.delete(); T.delete(); return 'choosable', it
        M = set(x for x in S.get_model() if x > 0)
        L = {v: [c for c in range(P) if l(v, c) in M] for v in V}
        if not T.solve(assumptions=[-y(v, c) for v in V for c in range(P) if l(v, c) not in M]):
            S.delete(); T.delete()
            assert colour_from_lists(G, L) is None          # cross-check with a fresh solver
            return 'not', L
        MM = set(x for x in T.get_model() if x > 0)
        col = {v: next(c for c in L[v] if y(v, c) in MM) for v in V}
        S.add_clause([-l(v, col[v]) for v in V])
    S.delete(); T.delete(); return 'budget', maxit
