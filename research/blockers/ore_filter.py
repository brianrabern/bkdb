"""All 5-Ore graphs on 9 and 13 vertices (Ore compositions from K5); which have maximum
degree 5, and in which of those the degree-5 vertices form a clique.

Result of 22 December 2026: order 9: 2 graphs, 1 of maximum degree 5, its two degree-5 vertices
are not adjacent; order 13: 23 graphs, 5 of maximum degree 5, with 4, 2, 2, 1, 1 edges among the
four degree-5 vertices; none has them pairwise adjacent.
Run:  python3 ore_filter.py
"""
import itertools

from clique_blockers import iso


def compose(G1, x, y, G2, z, N1):
    n1 = len(G1)
    relabel = {}
    k = n1
    for u in range(len(G2)):
        if u != z:
            relabel[u] = k
            k += 1
    adj = [set(s) for s in G1] + [set() for _ in range(len(G2) - 1)]
    adj[x].discard(y)
    adj[y].discard(x)
    for u in range(len(G2)):
        if u == z:
            continue
        for w in G2[u]:
            if w != z:
                adj[relabel[u]].add(relabel[w])
    for w in G2[z]:
        t = x if w in N1 else y
        adj[t].add(relabel[w])
        adj[relabel[w]].add(t)
    return adj


def all_comps(G1, G2):
    out = []
    for x in range(len(G1)):
        for y in G1[x]:
            if x < y:
                for z in range(len(G2)):
                    nb = sorted(G2[z])
                    for r in range(1, len(nb)):
                        for N1 in itertools.combinations(nb, r):
                            out.append(compose(G1, x, y, G2, z, set(N1)))
    return out


def dedup(gs):
    res = []
    for g in gs:
        if not any(iso(len(g), g, h) for h in res):
            res.append(g)
    return res


if __name__ == "__main__":
    K5 = [set(range(5)) - {i} for i in range(5)]
    ore9 = dedup(all_comps(K5, K5))
    ore13 = dedup([g for a in ore9 for g in all_comps(a, K5)] + [g for a in ore9 for g in all_comps(K5, a)])
    print("5-Ore graphs: order 9:", len(ore9), "order 13:", len(ore13))
    for name, L in (("9", ore9), ("13", ore13)):
        d5 = [g for g in L if max(len(s) for s in g) <= 5]
        print("order", name, "maximum degree 5:", len(d5))
        for g in d5:
            H = [u for u in range(len(g)) if len(g[u]) == 5]
            inside = sum(1 for a in H for b in H if a < b and b in g[a])
            print("   highs", len(H), "edges among them", inside, "clique:", inside == len(H) * (len(H) - 1) // 2)
