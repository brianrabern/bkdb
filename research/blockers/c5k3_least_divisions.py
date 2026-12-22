"""Least (6,1)-divisions of C5[K3], the counterexample one degree down (docs/TOWARD_BK9.md section 48).

Budgets 6 + 1 for 7 colours; the cost is (edges inside the sides) + 5 |V2|.
Result of 22 December 2026: 180 least divisions; every one has |V2| = 4 with exactly two edges inside
V2 (two blocks), V1 of maximum degree 6 and 6-colourable.  In the example division each single end of
a block can be added to V1 keeping it 6-colourable, its full neighbours across are pairwise adjacent,
and for every choice of one end from each block V1 plus the two ends is not 6-colourable.
Run:  python3 c5k3_least_divisions.py
"""
import collections
import itertools

from clique_blockers import four_col


def c5blow(sizes):
    V = [(i, j) for i in range(5) for j in range(sizes[i])]
    idx = {x: k for k, x in enumerate(V)}
    adj = [set() for _ in V]
    for a in V:
        for b in V:
            if a != b and (a[0] == b[0] or (a[0] - b[0]) % 5 in (1, 4)):
                adj[idx[a]].add(idx[b])
    return V, adj


if __name__ == "__main__":
    V, adj = c5blow([3] * 5)
    n = len(V)
    am = [sum(1 << w for w in adj[u]) for u in range(n)]
    full = (1 << n) - 1

    def cost(S, lam=5):
        m = 0
        for u in range(n):
            side = S if (S >> u) & 1 else (full ^ S)
            m += bin(am[u] & side).count("1")
        return m // 2 + lam * bin(S).count("1")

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
    for S in least:
        V2 = [u for u in range(n) if (S >> u) & 1]
        stats[(len(V2), sum(1 for a in V2 for b in V2 if a < b and b in adj[a]))] += 1
    print("(|V2|, edges inside V2) -> count:", dict(stats))

    def colourable(vs, k):
        pos = {u: i for i, u in enumerate(vs)}
        sub = [set(pos[w] for w in adj[u] if w in pos) for u in vs]
        return four_col(len(vs), sub, k) is not None

    S = least[0]
    V2 = [u for u in range(n) if (S >> u) & 1]
    V1 = [u for u in range(n) if not (S >> u) & 1]
    blocks = [(a, b) for a in V2 for b in V2 if a < b and b in adj[a]]
    print("example: V2 =", [V[u] for u in V2], "| V1 6-colourable:", colourable(V1, 6))
    for a, b in blocks:
        for x in (a, b):
            X = [w for w in adj[x] if w in V1 and len(adj[w] & set(V1)) == 6]
            print("  end", V[x], "| V1 + end 6-colourable:", colourable(V1 + [x], 6),
                  "| full neighbours across pairwise adjacent:", all(q in adj[p] for p in X for q in X if p != q))
    for choice in itertools.product(*blocks):
        print("  ends", [V[x] for x in choice], "| V1 + ends 6-colourable:", colourable(V1 + list(choice), 6))
