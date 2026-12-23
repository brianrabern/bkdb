"""Enumerate 5-critical graphs of maximum degree 5 whose degree-5 vertices (highs) induce a disjoint
union of cliques of prescribed sizes, and test the hypotheses of the graph-theoretic theorem of
docs/BOOK_SKELETON.md (Lemma F; Lean: BK9.V3.Static.impossible) with the high cliques as groups:
  single   : a vertex outside a 4-clique of highs has at most one neighbour in it;
  low cap  : every low has at most two high neighbours.
Lemma F says: a graph found here with 9n - 4e <= 2 (not 5-Ore) must violate one of the two.
The search is exhaustive for each (n, sizes) unless it reports a timeout.  Needs python-sat.
Lows are ordered by their adjacency to the highs (symmetry breaking).
"""
import itertools
import random
import sys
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


def more_colourings(n, adj, h, tries, keep, rng):
    """Several proper 4-colourings of a 4-colourable graph, from random vertex orders; those with the fewest
    same-coloured pairs that involve a low are kept (they give the strongest clauses)."""
    seen = {}
    for _ in range(tries):
        order = list(range(n))
        rng.shuffle(order)
        order.sort(key=lambda u: -len(adj[u]))
        col = [-1] * n

        def rec(i, used):
            if i == n:
                return True
            u = order[i]
            forb = {col[w] for w in adj[u] if col[w] >= 0}
            cs = [c for c in range(min(used + 1, 4)) if c not in forb]
            rng.shuffle(cs)
            for c in cs:
                col[u] = c
                if rec(i + 1, max(used, c + 1)):
                    return True
                col[u] = -1
            return False

        if rec(0, 0):
            key = frozenset(frozenset(u for u in range(n) if col[u] == c) for c in range(4))
            if key not in seen:
                score = sum(1 for u in range(n) for v in range(max(u + 1, h), n) if col[u] == col[v])
                seen[key] = (score, col[:])
    return [c for _, c in sorted(seen.values(), key=lambda t: t[0])[:keep]]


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


def search(n, sizes, tlimit=60, single=False, collex=False, ncuts=1, seed=1):
    """single: also require that no vertex outside a 4-clique of highs has two neighbours in it.
    collex: also order the highs inside each clique by their adjacency to the lows (sound together with
    the ordering of the lows: the lexicographically largest high-by-low matrix in its orbit has both).
    ncuts: number of 4-colourings used to cut off each 4-colourable candidate (every one gives a valid clause)."""
    h = sum(sizes)
    group = []
    for gi, sz in enumerate(sizes):
        group += [gi] * sz
    pool = IDPool()
    E = {}
    for i, j in itertools.combinations(range(n), 2):
        E[(i, j)] = pool.id(("e", i, j))
    s = Cadical153()
    for i, j in itertools.combinations(range(h), 2):
        s.add_clause([E[(i, j)]] if group[i] == group[j] else [-E[(i, j)]])
    deg = [5] * h + [4] * (n - h)
    for u in range(n):
        lits = [E[(min(u, v), max(u, v))] for v in range(n) if v != u]
        for cl in CardEnc.equals(lits=lits, bound=deg[u], vpool=pool).clauses:
            s.add_clause(cl)
    # lows in non-increasing lexicographic order of their adjacency to the highs
    for u in range(h, n - 1):
        w = u + 1
        eq = [pool.id(("q", u, k)) for k in range(h + 1)]
        s.add_clause([eq[0]])
        for k in range(h):
            a, b = E[(k, u)], E[(k, w)]
            s.add_clause([-eq[k], -b, a])
            s.add_clause([-eq[k], -a, -b, eq[k + 1]])
            s.add_clause([-eq[k], a, b, eq[k + 1]])
    if single:
        start = 0
        for sz in sizes:
            Q = list(range(start, start + sz))
            start += sz
            if sz == 4:
                for v in range(h, n):
                    for a, b in itertools.combinations(Q, 2):
                        s.add_clause([-E[(a, v)], -E[(b, v)]])
    if collex:
        for u in range(h - 1):
            w = u + 1
            if group[u] != group[w]:
                continue
            eq = [pool.id(("qc", u, k)) for k in range(n - h + 1)]
            s.add_clause([eq[0]])
            for k in range(n - h):
                a, b = E[(u, h + k)], E[(w, h + k)]
                s.add_clause([-eq[k], -b, a])
                s.add_clause([-eq[k], -a, -b, eq[k + 1]])
                s.add_clause([-eq[k], a, b, eq[k + 1]])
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
    rng = random.Random(seed)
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
            cols = [col]
            if ncuts > 1:
                cols += more_colourings(n, adj, h, 3 * ncuts, ncuts - 1, rng)
            for cc in cols:
                s.add_clause([E[(u, v)] for u, v in itertools.combinations(range(n), 2) if cc[u] == cc[v]])


def report(n, sizes, g):
    h = sum(sizes)
    e = sum(len(x) for x in g) // 2
    start, single = 0, True
    for sz in sizes:
        Q = set(range(start, start + sz))
        start += sz
        if sz == 4 and any(len(g[v] & Q) >= 2 for v in range(n) if v not in Q):
            single = False
    maxr = max(len(g[v] & set(range(h))) for v in range(h, n))
    p = 9 * n - 4 * e
    return "p=%d single=%s max highs at a low=%d%s" % (
        p, single, maxr, "  <-- CONTRADICTS LEMMA F" if p <= 2 and single and maxr <= 2 else "")


def partitions(h, maxpart=4):
    def rec(rest, cap):
        if rest == 0:
            yield ()
            return
        for a in range(min(rest, cap), 0, -1):
            for tail in rec(rest - a, a):
                yield (a,) + tail
    return list(rec(h, maxpart))


if __name__ == "__main__":
    tl = int(sys.argv[1]) if len(sys.argv) > 1 else 60
    for h, orders in ((4, range(7, 11)), (6, range(9, 12))):
        for sizes in partitions(h):
            for n in orders:
                status, tried, found = search(n, sizes, tl)
                print("n", n, "sizes", sizes, "|", status, "| candidates", tried, "| graphs", len(found), flush=True)
                for g in found:
                    print("    ", report(n, sizes, g), "|", [sorted(x) for x in g], flush=True)
