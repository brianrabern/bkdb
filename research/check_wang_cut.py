"""Check the overlap bound in docs/WANG_CUT.md for every clustered low split.

Run with Python 3 and NetworkX.  Only finite shape facts are tested.
"""
from itertools import combinations

import networkx as nx

from check_static_types import high_groups, splits


def releases(g, highs):
    # A releasable low touching highs sees exactly a full high component.
    # Adjacent releasables touching different components are impossible.
    components = high_groups(g)
    contacts = {v: set(g[v]) & highs for v in set(g) - highs}
    assert all(contacts.values())
    eligible = [v for v, q in contacts.items() if q in components]
    for n in range(len(eligible) + 1):
        for r in combinations(eligible, n):
            if all(contacts[u] == contacts[v] for u, v in combinations(r, 2)
                   if g.has_edge(u, v)):
                yield set(r)


def terminals(g, highs):
    for x, c in combinations(highs, 2):
        if g.has_edge(x, c):
            continue
        common = (set(g[x]) & set(g[c])) - highs
        for t in combinations(common, 3):
            if g.subgraph(t).size() == 3:
                yield x, c, set(t)
                yield c, x, set(t)


def check(g):
    highs = {v for v, d in g.degree() if d == 5}
    tests = 0
    no_mate = 0
    for r in releases(g, highs):
        assert len(r) <= (2 if len(g) == 9 else 1)
        for x, c, t in terminals(g, highs):
            assert not t & r
            # Any member of the later witness must fit its old surviving
            # neighbours plus its remaining allowance for outside edges.
            old = set(g) - {x}
            capacity = {v: 4 + int(v in highs | r) - len(set(g[v]) & old)
                        for v in old}
            possible = old - t
            # Keep vertices supporting at least four edges, even if each
            # uses its full allowance and ignores the rest of the world.
            # First remove c only, then use the cut in the large types.
            assert len(set(g[c]) & possible) + capacity[c] < 4
            possible.remove(c)
            # Wang's move needs a second releasable b beside x.
            if not set(g[x]) & (highs | r):
                if len(g) == 9 and r == set(g[c]) - t:
                    assert len(possible) == 4 and g.subgraph(possible).size() == 6
                    assert all(capacity[v] == 1 for v in possible)
                    no_mate += 1
                continue
            if len(g) == 9:
                for _ in range(2):
                    possible = {v for v in possible
                                if len(set(g[v]) & possible) + capacity[v] >= 4}
                assert not possible
            else:
                assert sum(capacity[v] for v in possible) <= 3
            tests += 1
    assert tests
    if len(g) == 9:
        assert no_mate == 2  # one per orientation
    return tests


if __name__ == "__main__":
    layer = [nx.complete_graph(5)]
    counts = {}
    while layer:
        order = len(layer[0])
        assert order <= 17
        if order > 5:
            counts[order] = len(layer)
            print(f"order {order}: {len(layer)} types, {sum(map(check, layer))} tests")
        nxt = []
        for g in layer:
            for f in splits(g):
                if not any(nx.is_isomorphic(f, other) for other in nxt):
                    nxt.append(f)
        layer = nxt
    assert counts == {9: 1, 13: 3, 17: 3}
