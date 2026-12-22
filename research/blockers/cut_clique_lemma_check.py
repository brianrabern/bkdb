"""Test of the clique lemma for least-edges divisions (docs/TOWARD_BK9.md section 47).

Lemma.  Let every vertex have degree at most 9 and let (B, H) minimise the number of edges
inside the two sides.  If v has 4 neighbours on its own side and degree 9, then its neighbours
on the other side that have 4 neighbours on their own side all have degree 9 and are pairwise
adjacent.

The script takes random graphs with degrees at most 9 on 14 to 16 vertices, finds every
least-edges division by exhaustion, and counts violations.
Result of 22 December 2026: 77 graphs, 220 divisions, 830 vertices v as in the lemma,
150 pairs to test, 0 non-adjacent pairs, 0 neighbours of degree below 9.
Run:  python3 cut_clique_lemma_check.py
"""
import itertools
import random


def rand_graph(n, d, rng):
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    rng.shuffle(pairs)
    adj = [0] * n
    deg = [0] * n
    for i, j in pairs:
        if deg[i] < d and deg[j] < d:
            adj[i] |= 1 << j
            adj[j] |= 1 << i
            deg[i] += 1
            deg[j] += 1
    return adj, deg


def check(n, adj, deg):
    full = (1 << n) - 1
    best = None
    cuts = []
    for S in range(1 << (n - 1)):
        mono = 0
        for u in range(n):
            side = S if (S >> u) & 1 else (full ^ S)
            mono += bin(adj[u] & side).count("1")
        if best is None or mono < best:
            best = mono
            cuts = [S]
        elif mono == best:
            cuts.append(S)
    st = dict(cuts=len(cuts), full=0, pairs=0, bad_pairs=0, low_in_X=0)
    for S in cuts:
        own = []
        for u in range(n):
            side = S if (S >> u) & 1 else (full ^ S)
            own.append(bin(adj[u] & side).count("1"))
        for v in range(n):
            if own[v] == 4 and deg[v] == 9:
                st["full"] += 1
                sidev = S if (S >> v) & 1 else (full ^ S)
                X = [w for w in range(n) if (adj[v] >> w) & 1 and not (sidev >> w) & 1 and own[w] == 4]
                st["low_in_X"] += sum(1 for w in X if deg[w] != 9)
                for a, b in itertools.combinations(X, 2):
                    st["pairs"] += 1
                    if not (adj[a] >> b) & 1:
                        st["bad_pairs"] += 1
    return st


if __name__ == "__main__":
    rng = random.Random(20261222)
    tot = dict(graphs=0, cuts=0, full=0, pairs=0, bad_pairs=0, low_in_X=0)
    for n, reps in ((14, 40), (15, 25), (16, 12)):
        for _ in range(reps):
            adj, deg = rand_graph(n, 9, rng)
            st = check(n, adj, deg)
            tot["graphs"] += 1
            for k in st:
                tot[k] += st[k]
    print(tot)
