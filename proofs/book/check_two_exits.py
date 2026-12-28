"""Two non-Ore witnesses meeting the local return tests, without a sink.

Run with python3 check_two_exits.py. No packages required. This example
tests the scope of Return.two_cuts. It does not model a primary division.
"""

from itertools import combinations


def neighbours(edges, v):
    return {a if b == v else b for a, b in edges if v in (a, b)}


def four_colourable(edges):
    """Exhaust all proper colourings up to renaming colours in order of use."""
    vertices = set().union(*edges)
    adj = {v: neighbours(edges, v) for v in vertices}
    colour = {}

    def search():
        if len(colour) == len(vertices):
            return True
        banned = {v: {colour[u] for u in adj[v] if u in colour}
                  for v in vertices - colour.keys()}
        v = max(banned, key=lambda u: (len(banned[u]), len(adj[u])))
        for i in range(min(4, 1 + len(set(colour.values())))):
            if i not in banned[v]:
                colour[v] = i
                if search():
                    return True
                del colour[v]
        return False

    return search()


def witness(x):
    # Start with the complement of a blow-up of the pentagon.
    part = [0, 1, 1, 2, 2, 3, 3, 4, 4]
    edges = {(a, b) for a, b in combinations(range(9), 2)
             if (part[a] - part[b]) % 5 not in (1, 4)}
    edges.remove((0, 3))
    # Replace edge 03 by a split K4, then split one of its vertices.
    edges.update({(0, 10), (3, 11), (3, 12), (10, 11), (10, 12), (11, 12)})
    edges.update({(0, x), (10, x), (11, x + 1), (12, x + 1)})
    edges.update(set(combinations(range(x, x + 5), 2)) - {(x, x + 1)})
    vertices = set().union(*edges)
    assert len(vertices) == 17 and len(edges) == 38
    assert 9 * len(vertices) - 4 * len(edges) == 1  # every 5-Ore graph has value 5
    assert not four_colourable(edges)
    assert all(four_colourable(edges - {e}) for e in edges)
    for v in vertices:
        assert len(neighbours(edges, v)) in (4, 5)
        assert four_colourable({e for e in edges if v not in e})
    return edges, vertices


def check():
    x, w, mate = 13, 18, 0
    j, old = witness(x)
    k, new = witness(w)
    g = j | k | {(x, w)}
    a = old - {x}
    s = a & new
    b = new - s - {w}
    slack = {11, 12}

    def n(v):
        return neighbours(g, v)

    assert {e for e in g if set(e) <= old} == j
    assert {e for e in g if set(e) <= new} == k
    assert four_colourable({e for e in g if set(e) <= a})
    assert x not in new and w not in old and mate in s
    assert len(n(mate) & old) == len(n(mate) & new) == 5
    assert len(n(x) & old) == len(n(w) & new) == 5
    assert n(w) & a == n(x) & s == {mate, 10}
    for v in (w, mate):
        assert (n(x) & new) - {v} <= n(v)  # reverse trials
    for v in s:
        assert len(n(v) & (a | new)) == len(n(v) & old) + int(v in slack)
    assert {(u, v) for u in s for v in n(u) & b} == {(11, 19), (12, 19)}
    assert len(n(w) & b) == 3
    for u in slack:
        assert len(n(u) & old) == 4
        assert n(u).isdisjoint({x, w, mate})
        # An actual releasing low here would force 19 fixed by ExitStar.
        assert 3 in n(u) and len(n(3) & old) == len(n(19) & new) == 5
    print("Both 17-vertex witnesses are 5-critical. Both exits lead to 19.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so all checks execute.")
    check()
