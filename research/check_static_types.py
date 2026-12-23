"""Generate low splits with clustered highs and test the static hypotheses.

Run with Python 3 and NetworkX. Independent of the cut argument.
"""

from collections import Counter
from itertools import combinations
import networkx as nx


def high_groups(g):
    high = {v for v, d in g.degree() if d == 5}
    return list(nx.connected_components(g.subgraph(high)))


def clustered(g):
    return all(2*g.subgraph(q).size() == len(q)*(len(q)-1) for q in high_groups(g))


def splits(g):
    x, y, a, b, c = range(max(g) + 1, max(g) + 6)
    for v, degree in g.degree():
        if degree != 4:
            continue
        first, *rest = g[v]
        for second in rest:
            f = g.copy()
            f.remove_node(v)
            for u in g[v]:
                f.add_edge(x if u in (first, second) else y, u)
            for tip in (x, y):
                f.add_edges_from(combinations([tip, a, b, c], 2))
            if clustered(f):
                yield f


def static(g):
    # Each nonempty group of highs must be exactly one high component.
    # Try all disjoint extensions by low vertices.
    groups = high_groups(g)
    low = {v for v, d in g.degree() if d == 4}
    high = set(g) - low

    def extend(i, free):
        if i == len(groups):
            return all(len(set(g[v]) & high) <= 2 for v in free)
        q = groups[i]
        eligible = [v for v in free if q <= set(g[v]) and len(set(g[v]) & (high-q)) <= 2]
        for n in range(min(4-len(q), len(eligible))+1):
            for extra in combinations(eligible, n):
                if any(not g.has_edge(u, v) for u, v in combinations(extra, 2)):
                    continue
                group = q.union(extra)
                if len(group) == 4 and any(len(set(g[v]) & group) > 1 for v in set(g)-group):
                    continue
                if extend(i+1, free.difference(extra)):
                    return True
        return False

    return extend(0, low)


def four_colourable(g):
    """Exact backtracking, trying only the first unused colour by symmetry."""
    neighbours = {v: set(g[v]) for v in g}
    colour = {}

    def search():
        if len(colour) == len(g):
            return True
        banned = {v: {colour[u] for u in adj if u in colour}
                  for v, adj in neighbours.items() if v not in colour}
        v = max(banned, key=lambda x: (len(banned[x]), len(neighbours[x])))
        for i in range(min(4, len(set(colour.values()))+1)):
            if i not in banned[v]:
                colour[v] = i
                if search():
                    return True
                del colour[v]
        return False

    return search()


def critical(g):
    if four_colourable(g):
        return False
    for u, v in g.edges:
        f = g.copy()
        f.remove_edge(u, v)
        if not four_colourable(f):
            return False
    return True


def profile(g):
    high = {v for v, d in g.degree() if d == 5}
    # For each low seeing three highs, count edges among those highs.
    marks = tuple(sorted(g.subgraph(set(g[v]) & high).size() for v in set(g)-high
                         if len(set(g[v]) & high) == 3))
    return (tuple(sorted(map(len, high_groups(g)))), marks)


if __name__ == "__main__":
    layer = [nx.complete_graph(5)]
    counts = {}
    while layer:
        order = len(layer[0])
        assert order <= 17
        assert all(critical(g) for g in layer)
        counts[order] = (len(layer), sum(map(static, layer)))
        print(order, counts[order], Counter((profile(g), static(g)) for g in layer))
        nxt = []
        for g in layer:
            for f in splits(g):
                if not any(nx.is_isomorphic(f, other) for other in nxt):
                    nxt.append(f)
        layer = nxt
    assert counts == {5: (1, 1), 9: (1, 1), 13: (3, 3), 17: (3, 2)}
