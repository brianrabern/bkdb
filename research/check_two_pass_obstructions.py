"""Check the two structural obstructions of docs/TWO_PASSES.md.

Enumerate every subset of high vertices as 'exceptional'. This even
allows adjacent highs to have different statuses, a relaxation of the
pool model. Use exactly the four local tests of ReservedOn.lean.
"""

from collections import Counter
from itertools import combinations, product
import networkx as nx
from check_static_types import splits


def survivors(g):
    high = {v for v, d in g.degree() if d == 5}
    low = set(g) - high
    paired = {v for v in high if high.intersection(g[v])}
    terminal = []
    for a, b in combinations(high, 2):
        common = low.intersection(g[a], g[b])
        if b not in g[a] and any(g.subgraph(t).size() == 3
                                 for t in combinations(common, 3)):
            terminal.append((a, b))
    tips = {a for ab in terminal for a in ab}
    isolated = {a for a in tips - paired
                if all((high - {a}).intersection(g[u]) for u in g[a])}
    triple = {v for v in low if len(paired.intersection(g[v])) == 3}
    completion = [paired.intersection(g[v]) for v in triple if triple.intersection(g[v])]
    count = 0
    for size in range(len(high)+1):
        for selected in combinations(high, size):
            exc = set(selected)
            if isolated & exc:
                continue
            if any(g.subgraph(row - exc).size() == 0 for row in completion):
                continue
            if any(not exc.intersection(pair) for pair in terminal):
                continue
            # Two adjacent tips cannot both have nonexceptional partners.
            pressure = {x for a, b in terminal for x, y in ((a, b), (b, a)) if y not in exc}
            if g.subgraph(pressure).size():
                continue
            count += 1
    return count


if __name__ == '__main__':
    layer = [nx.complete_graph(5)]
    expected = {5: [1], 9: [3], 13: [0]*3, 17: [0]*3}
    observed = {}
    while layer:
        order = len(layer[0])
        observed[order] = sorted(map(survivors, layer))
        nxt = []
        for g in layer:
            for f in splits(g):
                if not any(nx.is_isomorphic(f, other) for other in nxt):
                    nxt.append(f)
        layer = nxt
    print('Surviving exceptional sets by order, one count per type:', observed)
    assert observed == expected

    # One vacancy per pool. At each vertex name the other endpoint
    # of the vacant incidence.
    counts = Counter(
        sum(left[i] != j and right[j] != i for i in range(2) for j in range(3))
        for left in product(range(3), repeat=2)
        for right in product(range(2), repeat=3)
    )
    assert counts == {1: 12, 2: 48, 3: 12}
    print("Live pairs in K2,3, by number of states:", dict(counts))
