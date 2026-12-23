"""A faster search for counterexamples to the high-cliques conjecture (docs/HIGH_CLIQUES.md).

Same SAT model as high_cliques.py (5-critical, maximum degree 5, highs in disjoint cliques of given sizes,
no vertex outside a 4-clique of highs with two neighbours in it), plus constraints that every counterexample
of least order satisfies:

  gallai   the lows induce a Gallai forest, so every 4-cycle of lows has both chords      (Gallai)
  lemmaF   some low has at least three high neighbours        (Lemma F, Lean: Static.impossible)
  ore      no two non-adjacent highs are both complete to a triangle of lows
           (such a pair separates the graph; least order + the Reduction Theorem, HIGH_CLIQUES section 5)
  kernel   for I independent and B containing I: e(I, B - I) < sum over B of (d - 3), added lazily as clauses
           (Kierstead-Rabern; HIGH_CLIQUES section 7); off by default, it slows the search

Usage: python3 high_cliques2.py n s1,s2,... [time limit in seconds]
"""
import itertools
import random
import sys
import time

from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Cadical153

from high_cliques import four_col, more_colourings, iso, report


def kernel_violation(n, h, adj, maxsize=5):
    """An independent set I and a set S with e(I, S) >= sum of (d-3) over I and S, or None."""
    w = [2] * h + [1] * (n - h)
    best = None
    verts = list(range(n))
    for size in range(2, maxsize + 1):
        for I in itertools.combinations(verts, size):
            if any(b in adj[a] for a, b in itertools.combinations(I, 2)):
                continue
            Iset = set(I)
            cost = sum(w[x] for x in I)
            gain, S = 0, []
            for v in verts:
                if v in Iset:
                    continue
                r = len(adj[v] & Iset)
                if r > w[v]:
                    gain += r - w[v]
                    S.append(v)
            if gain >= cost and (best is None or len(I) + len(S) < best[0]):
                best = (len(I) + len(S), I, S)
        if best:
            return best[1], best[2]
    return None


def build(n, sizes, single=True, lemmaF=True, ore=True, gallai=True, crit=True):
    """The SAT model. With crit=False the criticality clauses are left out (a weaker formula: if it has no
    solution under some assumptions, neither has the full one). Returns (solver, E, e)."""
    h = sum(sizes)
    group = []
    for gi, sz in enumerate(sizes):
        group += [gi] * sz
    pool = IDPool()
    E = {}
    for i, j in itertools.combinations(range(n), 2):
        E[(i, j)] = pool.id(("e", i, j))

    def e(i, j):
        return E[(min(i, j), max(i, j))]

    s = Cadical153()
    for i, j in itertools.combinations(range(h), 2):
        s.add_clause([E[(i, j)]] if group[i] == group[j] else [-E[(i, j)]])
    deg = [5] * h + [4] * (n - h)
    for u in range(n):
        lits = [e(u, v) for v in range(n) if v != u]
        for cl in CardEnc.equals(lits=lits, bound=deg[u], vpool=pool).clauses:
            s.add_clause(cl)
    lows = list(range(h, n))
    # symmetry: lows in non-increasing lexicographic order of adjacency to the highs
    for u in range(h, n - 1):
        w = u + 1
        eq = [pool.id(("q", u, k)) for k in range(h + 1)]
        s.add_clause([eq[0]])
        for k in range(h):
            a, b = E[(k, u)], E[(k, w)]
            s.add_clause([-eq[k], -b, a])
            s.add_clause([-eq[k], -a, -b, eq[k + 1]])
            s.add_clause([-eq[k], a, b, eq[k + 1]])
    # symmetry: highs inside a clique ordered by adjacency to the lows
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
    # single contact with 4-cliques of highs
    start = 0
    for sz in sizes:
        Q = list(range(start, start + sz))
        start += sz
        if sz == 4 and single:
            for v in lows:
                for a, b in itertools.combinations(Q, 2):
                    s.add_clause([-E[(a, v)], -E[(b, v)]])
    # gallai: every 4-cycle of lows has both chords
    for a, b, c, d in (itertools.combinations(lows, 4) if gallai else ()):
        for x, y, z, t in ((a, b, c, d), (a, b, d, c), (a, c, b, d)):
            cyc = [-e(x, y), -e(y, z), -e(z, t), -e(t, x)]
            s.add_clause(cyc + [e(x, z)])
            s.add_clause(cyc + [e(y, t)])
    # lemmaF: some low has at least three high neighbours
    tv = []
    for v in lows:
        t = pool.id(("t", v))
        tv.append(t)
        for S in itertools.combinations(range(h), h - 2):
            s.add_clause([-t] + [E[(k, v)] for k in S])
    if lemmaF:
        s.add_clause(tv)
    # ore: no two non-adjacent highs complete to a triangle of lows
    for x, y in (itertools.combinations(range(h), 2) if ore else ()):
        if group[x] == group[y]:
            continue
        for a, b, c in itertools.combinations(lows, 3):
            s.add_clause([-E[(x, a)], -E[(x, b)], -E[(x, c)], -E[(y, a)], -E[(y, b)], -E[(y, c)],
                          -e(a, b), -e(a, c), -e(b, c)])
    # criticality: for every edge, a 4-colouring of the graph without it
    for (i, j), eij in (E.items() if crit else ()):
        c = {(u, k): pool.id(("c", i, j, u, k)) for u in range(n) for k in range(4)}
        for u in range(n):
            s.add_clause([-eij] + [c[(u, k)] for k in range(4)])
        for (u, v), euv in E.items():
            if (u, v) == (i, j):
                continue
            for k in range(4):
                s.add_clause([-eij, -euv, -c[(u, k)], -c[(v, k)]])
    return s, E, e


def search(n, sizes, tlimit=600, ncuts=4, seed=1, kernel=False, log=None, single=True, lemmaF=True, ore=True,
           gallai=True, assume=()):
    """assume: triples (i, j, value) fixing edge variables, used to split the search into parts
    (high_cliques_split.py)."""
    h = sum(sizes)
    s, E, e = build(n, sizes, single, lemmaF, ore, gallai)
    for i, j, val in assume:
        s.add_clause([e(i, j) if val else -e(i, j)])
    t0 = time.time()
    tried = kcuts = 0
    found = []
    rng = random.Random(seed)
    while True:
        if time.time() - t0 > tlimit:
            s.delete()
            return "timeout", tried, kcuts, found
        if not s.solve():
            s.delete()
            return "exhausted", tried, kcuts, found
        tried += 1
        if log and tried % 200 == 0:
            print("   ...", tried, "candidates,", kcuts, "kernel cuts,", int(time.time() - t0), "s", file=log, flush=True)
        model = set(x for x in s.get_model() if x > 0)
        adj = [set() for _ in range(n)]
        for (i, j), ev in E.items():
            if ev in model:
                adj[i].add(j)
                adj[j].add(i)
        if kernel:
            kv = kernel_violation(n, h, adj, maxsize=4)
            if kv:
                I, S = kv
                clause = [-e(a, b) for a in I for b in S if b in adj[a]]
                clause += [e(a, b) for a, b in itertools.combinations(I, 2) if not (a < h and b < h)]
                s.add_clause(clause)
                kcuts += 1
                continue
        col = four_col(n, adj)
        if col is None:
            if not any(iso(n, adj, g) for g in found):
                found.append(adj)
            s.add_clause([-E[(i, j)] for i in range(n) for j in adj[i] if i < j])
        else:
            cols = [col] + more_colourings(n, adj, h, 3 * ncuts, ncuts - 1, rng)
            for cc in cols:
                s.add_clause([E[(u, v)] for u, v in itertools.combinations(range(n), 2) if cc[u] == cc[v]])


if __name__ == "__main__":
    n = int(sys.argv[1])
    sizes = tuple(int(x) for x in sys.argv[2].split(","))
    tl = int(sys.argv[3]) if len(sys.argv) > 3 else 600
    t = time.time()
    status, tried, kcuts, found = search(n, sizes, tl, log=sys.stdout)
    print("n", n, "sizes", sizes, "|", status, "| candidates", tried, "| kernel cuts", kcuts, "| graphs", len(found),
          "| secs", int(time.time() - t), flush=True)
    for g in found:
        print("    ", report(n, sizes, g), "|", [sorted(x) for x in g], flush=True)
