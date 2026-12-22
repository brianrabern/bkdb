"""Enumerate 5-critical graphs of maximum degree 5 whose degree-5 vertices form a clique.

Used in docs/TOWARD_BK9.md section 47 (the one-block lemma).  Needs python-sat.
For n vertices and h high vertices (0..h-1, degree 5, pairwise adjacent; the rest degree 4)
the SAT instance encodes: exact degrees; every edge critical (a 4-colouring of the graph
minus that edge is part of the model).  Non-4-colourability is enforced lazily: a model that
is 4-colourable is cut off by the clause "some pair inside a colour class is an edge".
The loop ends when the instance is unsatisfiable, so the list is exhaustive for that (n, h).
The number of high vertices must be even (degree sum), so odd h is skipped.

Run:  python3 clique_blockers.py
Result of 22 December 2026 (linked computer, 2 s): h = 2, n = 6..9: none;
h = 4: n = 7, 8: none; n = 9: one graph, C5[K2] minus a vertex; n = 10: one graph.
"""
import itertools
import time

from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Cadical153


def four_col(n, adj, k=4):
    order = sorted(range(n), key=lambda u: -len(adj[u]))
    col = [-1] * n

    def rec(i, used):
        if i == n:
            return True
        u = order[i]
        forb = {col[w] for w in adj[u] if col[w] >= 0}
        for c in range(min(used + 1, k)):
            if c not in forb:
                col[u] = c
                if rec(i + 1, max(used, c + 1)):
                    return True
                col[u] = -1
        return False

    return col[:] if rec(0, 0) else None


def iso(n, a, b):
    if sorted(len(x) for x in a) != sorted(len(x) for x in b):
        return False

    def inv(adj, u):
        return (len(adj[u]), tuple(sorted(len(adj[w]) for w in adj[u])),
                sum(1 for x in adj[u] for y in adj[u] if x < y and y in adj[x]))

    ia = [inv(a, u) for u in range(n)]
    ib = [inv(b, u) for u in range(n)]
    if sorted(ia) != sorted(ib):
        return False
    order = sorted(range(n), key=lambda u: (ia.count(ia[u]), u))
    m = {}
    used = set()

    def rec(i):
        if i == n:
            return True
        u = order[i]
        for w in range(n):
            if w in used or ib[w] != ia[u]:
                continue
            if all((m[x] in b[w]) == (x in a[u]) for x in m):
                m[u] = w
                used.add(w)
                if rec(i + 1):
                    return True
                del m[u]
                used.discard(w)
        return False

    return rec(0)


def search_clique(n, h, tlimit=600):
    pool = IDPool()
    E = {}
    for i, j in itertools.combinations(range(n), 2):
        E[(i, j)] = pool.id(("e", i, j))
    s = Cadical153()
    for i, j in itertools.combinations(range(h), 2):
        s.add_clause([E[(i, j)]])
    deg = [5] * h + [4] * (n - h)
    for u in range(n):
        lits = [E[(min(u, v), max(u, v))] for v in range(n) if v != u]
        for cl in CardEnc.equals(lits=lits, bound=deg[u], vpool=pool).clauses:
            s.add_clause(cl)
    for (i, j), eij in E.items():
        c = {(u, k): pool.id(("c", i, j, u, k)) for u in range(n) for k in range(4)}
        for u in range(n):
            s.add_clause([-eij] + [c[(u, k)] for k in range(4)])
        for (u, v), euv in E.items():
            if (u, v) == (i, j):
                continue
            for k in range(4):
                s.add_clause([-eij, -euv, -c[(u, k)], -c[(v, k)]])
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
        col = four_col(n, adj)
        if col is None:
            if not any(iso(n, adj, g) for g in found):
                found.append(adj)
            s.add_clause([-E[(i, j)] for i in range(n) for j in adj[i] if i < j])
        else:
            s.add_clause([E[(u, v)] for u, v in itertools.combinations(range(n), 2) if col[u] == col[v]])


def c5k2_minus_vertex():
    V = [(i, j) for i in range(5) for j in range(2)]
    V.remove((0, 1))
    idx = {x: k for k, x in enumerate(V)}
    adj = [set() for _ in V]
    for a in V:
        for b in V:
            if a != b and (a[0] == b[0] or (a[0] - b[0]) % 5 in (1, 4)):
                adj[idx[a]].add(idx[b])
    return adj


if __name__ == "__main__":
    for h, orders in ((2, range(6, 10)), (4, range(7, 11))):
        for n in orders:
            status, tried, found = search_clique(n, h)
            print("n", n, "highs", h, "|", status, "| candidates", tried, "| graphs", len(found))
            for g in found:
                e = sum(len(x) for x in g) // 2
                print("   edges", e, "9n-4e =", 9 * n - 4 * e,
                      "| C5[K2] minus a vertex:", n == 9 and iso(9, g, c5k2_minus_vertex()))
                print("   adjacency", [sorted(x) for x in g])
