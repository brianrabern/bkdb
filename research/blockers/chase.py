"""Check every inclusion-minimal target on small list and matching examples."""
from itertools import combinations, product
from collections import defaultdict
from random import Random


def check(adj, lists, ban):
    """Group completions by changed set, then reconstruct each minimal one."""
    n = len(adj)
    vertices = range(n)

    def good(f):
        return all(f[v] is None or all(f[u] is None or f[v] != ban[v, u][f[u]]
                                      for u in adj[v]) for v in vertices)

    complete = [g for g in product(*lists) if good(g)]
    if not complete:
        return 0
    checked = 0
    for r in vertices:
        domains = [([None] if v == r else lists[v]) for v in vertices]
        for original in product(*domains):
            if not good(original):
                continue
            targets = defaultdict(list)
            for g in complete:
                targets[frozenset(i for i in vertices if original[i] != g[i])].append(g)
            for support, goals in targets.items():
                if any(t < support for t in targets):
                    continue
                for g in goals:
                    x, f, path = r, list(original), []
                    while True:
                        assert x not in path and x in support and f[x] is None
                        path.append(x)
                        blocked = [ban[x, y][f[y]] for y in adj[x]]
                        if g[x] not in blocked:
                            f[x] = g[x]
                            break
                        assert set(blocked) == set(lists[x])
                        y, = [y for y in adj[x] if ban[x, y][f[y]] == g[x]]
                        f[x], f[y] = g[x], None
                        assert good(f)
                        x = y
                    assert set(path) == support and tuple(f) == g
                    checked += 1
    return checked


def run():
    rng = Random(2026)
    counts = [0, 0, 0]
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            adj = [set() for _ in range(n)]
            for i, (a, b) in enumerate(pairs):
                if mask & (1 << i):
                    adj[a].add(b)
                    adj[b].add(a)
            if max(map(len, adj)) > 3:
                continue
            k = 3
            same = {(i, j): list(range(k)) for i in range(n) for j in adj[i]}
            counts[0] += check(adj, [list(range(k))]*n, same)
            lists = [rng.sample(range(k), max(1, len(row))) for row in adj]
            counts[1] += check(adj, lists, same)
            perm = {}
            for i, j in pairs:
                if j in adj[i]:
                    p = rng.sample(range(k), k)
                    perm[i, j] = p
                    perm[j, i] = [p.index(t) for t in range(k)]
            counts[2] += check(adj, lists, perm)
    print("Minimal completions replayed (ordinary, lists, edge permutations):", counts)


if __name__ == '__main__':
    run()
