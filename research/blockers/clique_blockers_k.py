"""k-critical graphs of maximum degree k whose degree-k vertices form a clique (general k).

Same method as clique_blockers.py: SAT with lazy refutation of (k-1)-colourable candidates; a run
that ends "exhausted" is exhaustive for that (order, number of highs).

Result of 22 December 2026 for k = 8 (linked computer): no graph at
(order, highs) = (15,7), (13,7), (11,7), (9,7), (12,6), (10,6), (11,5), (9,5), (10,4), (9,3), all exhaustive
(the first took 123 s and 15,268 candidates).  Controls: K8 found at (8,0); C5[K2] minus a vertex found
with k = 5 at (9,4).  With the Kostochka-Yancey bounds this gives: an 8-critical graph of maximum
degree 8 whose degree-8 vertices are pairwise adjacent is K8.
Run:  python3 clique_blockers_k.py
"""
import itertools
import time

from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Cadical153

from clique_blockers import four_col, iso


def search_k(n, h, k, tlimit=900):
    pool = IDPool()
    E = {}
    for i, j in itertools.combinations(range(n), 2):
        E[(i, j)] = pool.id(("e", i, j))
    s = Cadical153()
    for i, j in itertools.combinations(range(h), 2):
        s.add_clause([E[(i, j)]])
    deg = [k] * h + [k - 1] * (n - h)
    for u in range(n):
        lits = [E[(min(u, v), max(u, v))] for v in range(n) if v != u]
        for cl in CardEnc.equals(lits=lits, bound=deg[u], vpool=pool).clauses:
            s.add_clause(cl)
    if h == k - 1:  # a low vertex adjacent to all highs would give a k-clique
        for y in range(h, n):
            s.add_clause([-E[(t, y)] for t in range(h)])
    for (i, j), eij in E.items():
        c = {(u, q): pool.id(("c", i, j, u, q)) for u in range(n) for q in range(k - 1)}
        for u in range(n):
            s.add_clause([-eij] + [c[(u, q)] for q in range(k - 1)])
        for (u, v), euv in E.items():
            if (u, v) == (i, j):
                continue
            for q in range(k - 1):
                s.add_clause([-eij, -euv, -c[(u, q)], -c[(v, q)]])
    t0 = time.time()
    tried = 0
    found = []
    while True:
        if time.time() - t0 > tlimit:
            s.delete()
            return "timeout", tried, found
        if not s.solve():
            s.delete()
            return "exhausted", tried, found
        tried += 1
        model = set(x for x in s.get_model() if x > 0)
        adj = [set() for _ in range(n)]
        for (i, j), e in E.items():
            if e in model:
                adj[i].add(j)
                adj[j].add(i)
        col = four_col(n, adj, k - 1)
        if col is None:
            if not any(iso(n, adj, g) for g in found):
                found.append(adj)
            s.add_clause([-E[(i, j)] for i in range(n) for j in adj[i] if i < j])
        else:
            s.add_clause([E[(u, v)] for u, v in itertools.combinations(range(n), 2) if col[u] == col[v]])


if __name__ == "__main__":
    print("control k=8 (8,0):", search_k(8, 0, 8, 30)[0::2][0], len(search_k(8, 0, 8, 30)[2]))
    print("control k=5 (9,4):", len(search_k(9, 4, 5, 30)[2]))
    cases = [(15, 7), (13, 7), (11, 7), (9, 7), (12, 6), (10, 6), (11, 5), (9, 5), (10, 4), (9, 3),
             (9, 1), (10, 2), (11, 3), (12, 4), (13, 5), (14, 6), (15, 5), (16, 6), (17, 7)]
    for n, h in cases:
        status, tried, found = search_k(n, h, 8)
        print("k=8 n", n, "highs", h, "|", status, "| candidates", tried, "| graphs", len(found), flush=True)
