"""Least (4,3)-divisions of C5[K3] (docs/TOWARD_BK9.md section 48(d)).

Budgets 4 + 3 for 7 colours; the cost is (edges inside the sides) + |V2|, V2 the side with 3 colours.
Blocks: 5-clique components of V1 and 4-clique components of V2.
Result of 22 December 2026: 75 least divisions; 45 have exactly one block (a 4-clique in V2), 30 have
two (one on each side).  In the 45 one-block divisions, each of the 180 block vertices v lies in a
5-clique v + (four neighbours in V1); the component of v in G[V1 + v] has 9 vertices and 18 edges and
is not 4-colourable.  So one degree down the one-block case occurs, with every block vertex of type K.
Run:  python3 c5k3_least_divisions_43.py
"""
import collections
import itertools

from c5k3_least_divisions import c5blow
from clique_blockers import four_col


def main():
    V, adj = c5blow([3] * 5)
    n = len(V)
    am = [sum(1 << w for w in adj[u]) for u in range(n)]
    full = (1 << n) - 1

    def cost(S):
        m = 0
        for u in range(n):
            side = S if (S >> u) & 1 else (full ^ S)
            m += bin(am[u] & side).count("1")
        return m // 2 + bin(S).count("1")

    def comps(vs):
        vs = set(vs)
        out = []
        while vs:
            stack = [vs.pop()]
            comp = set(stack)
            while stack:
                u = stack.pop()
                for w in adj[u]:
                    if w in vs:
                        vs.discard(w)
                        comp.add(w)
                        stack.append(w)
            out.append(comp)
        return out

    def is_clique(c):
        return all(b in adj[a] for a in c for b in c if a != b)

    def colourable(vs, k):
        vs = list(vs)
        pos = {u: i for i, u in enumerate(vs)}
        return four_col(len(vs), [set(pos[w] for w in adj[u] if w in pos) for u in vs], k) is not None

    best = None
    least = []
    for S in range(1 << n):
        c = cost(S)
        if best is None or c < best:
            best, least = c, [S]
        elif c == best:
            least.append(S)
    print("least cost", best, "| least divisions", len(least))
    stats = collections.Counter()
    types = collections.Counter()
    for S in least:
        V2 = [u for u in range(n) if (S >> u) & 1]
        V1 = [u for u in range(n) if not (S >> u) & 1]
        b1 = [c for c in comps(V1) if len(c) == 5 and is_clique(c)]
        b2 = [c for c in comps(V2) if len(c) == 4 and is_clique(c)]
        stats[(len(b1), len(b2))] += 1
        if len(b1) + len(b2) == 1 and b2:
            for v in b2[0]:
                comp = [c for c in comps(V1 + [v]) if v in c][0]
                inK5 = any(is_clique(set(q) | {v}) for q in itertools.combinations(adj[v] & set(V1), 4))
                types[(len(comp), sum(len(adj[u] & comp) for u in comp) // 2, colourable(comp, 4), inK5)] += 1
    print("(5-clique blocks in V1, 4-clique blocks in V2) -> count:", dict(stats))
    print("(order, edges, 4-colourable, v in a 5-clique across) -> count:", dict(types))


if __name__ == "__main__":
    main()
