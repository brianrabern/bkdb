"""Check the three deletions on all clustered low-split histories.

Counts histories with multiplicity, not isomorphism types. Start with K5
and retain all splits with clustered highs. See docs/SEVEN_STATIC_GRAPHS.md
for the reason this covers the clustered 5-Ore examples.
"""
from itertools import combinations


def clique(graph, vertices):
    return all(j in graph[i] for i, j in combinations(vertices, 2))


def splits(graph):
    n = len(graph)
    for x, neighbors in enumerate(graph):
        if len(neighbors) != 4:
            continue
        a, *rest = sorted(neighbors)
        for b in rest:
            # Put a on the x side to count each unordered partition once.
            h = [s.copy() for s in graph]
            triangle = set(range(n + 1, n + 4))
            h[x] = {a, b} | triangle
            h.append((neighbors - {a, b}) | triangle)
            for i in neighbors - {a, b}:
                h[i].remove(x)
                h[i].add(n)
            h.extend((triangle | {x, n}) - {i} for i in sorted(triangle))
            highs = {i for i, row in enumerate(h) if len(row) == 5}
            if all(clique(h, h[i] & highs) for i in highs):
                yield h


def colorable(graph, deleted=(), link=None):
    adj = [s - set(deleted) for s in graph]
    if link:
        a, b = link
        adj[a].add(b)
        adj[b].add(a)

    def extend(uncolored, colors):
        if not uncolored:
            return True
        # Unused colors are interchangeable.
        palette = set(range(min(4, 1 + len(set(colors.values())))))
        avail = {i: palette - {colors[j] for j in adj[i] if j in colors}
                 for i in uncolored}
        v = min(uncolored, key=lambda i: (len(avail[i]), -len(adj[i])))
        return any(extend(uncolored - {v}, {**colors, v: a}) for a in avail[v])

    return extend(set(range(len(graph))) - set(deleted), {})


def main():
    graphs = [[set(range(5)) - {i} for i in range(5)]]
    print("order histories pairs tests")
    for n in (5, 9, 13, 17):
        tests = hits = 0
        for g in graphs:
            assert not colorable(g)
            found = False
            for x, y in combinations(range(n), 2):
                if x in g[y] or min(len(g[x]), len(g[y])) < 5:
                    continue
                t = g[x] & g[y]
                if len(t) < 3:
                    continue
                assert len(t) == 3 and clique(g, t)
                hits += 1
                found = True
                for u, v in [(x, y), (y, x)]:
                    for w in g[v] - t:
                        deleted = (g[u] - t) | {w}
                        assert colorable(g, deleted)
                        assert not colorable(g, deleted, (u, v))
                        tests += 1
            assert found == (n != 5)
        print(n, len(graphs), hits, tests)
        graphs = [h for g in graphs for h in splits(g)]
    assert not graphs


if __name__ == "__main__":
    main()
