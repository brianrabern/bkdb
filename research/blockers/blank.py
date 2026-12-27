"""Slide to a missing label by at most two circuits after picking a root.

Vertices are 0,...,n-1. Input labels use None at the blank. No packages.
See docs/BLANK.md. A simple implementation prioritizing a short certificate.
"""
from collections import deque
from itertools import product
from random import Random


def tree(adj, start, avoid=()):
    parent = {start: None}
    todo = deque([start])
    while todo:
        u = todo.popleft()
        for v in adj[u]:
            if v not in parent and v not in avoid:
                parent[v] = u
                todo.append(v)
    return parent


def path(parent, v):
    rev = []
    while v is not None:
        rev.append(v)
        v = parent[v]
    return rev[::-1]


def solve(adj, k, labels):
    """Return the walk of the blank (including its start) and final label."""
    n = len(adj)
    assert k >= 3 and labels.count(None) == 1 and n == len(labels)
    assert all(v is None or v in range(k) for v in labels)
    assert all(i not in row and len(row) <= k and all(i in adj[j] for j in row)
               for i, row in enumerate(adj))
    f = labels[:]
    blank = f.index(None)
    walk = [blank]

    def missing():
        return set(range(k)).difference(f[v] for v in adj[blank])

    def travel(route):
        nonlocal blank
        assert route[0] == blank
        for v in route[1:]:
            if missing():
                return
            assert v in adj[blank]
            f[blank], f[v] = f[v], None
            blank = v
            walk.append(v)

    parent = tree(adj, blank)
    assert len(parent) == n
    # The last discovery is a leaf of the search tree.
    x = next((v for v in parent if len(adj[v]) < k), next(reversed(parent)))
    travel(path(parent, x))
    if not missing():
        assert n > k+1, "complete graph"
        outer = set(range(n)) - adj[x] - {x}
        v = next(b for b in outer if adj[b] & adj[x])
        comp = tree(adj, v, adj[x] | {x})
        doors = {a: next(b for b in adj[a] if b in comp)
                 for a in adj[x] if not adj[a].isdisjoint(comp)}
        y = next(iter(doors))
        if len(doors) == 1:
            t = f[doors[y]]
        else:
            z = next(a for a in doors if a != y)
            t = min(set(range(k)) - {f[doors[y]], f[doors[z]]})
        w = next(a for a in adj[x] if f[a] == t)
        route = tree(adj, w, {x} | set(comp))
        end = next(a for a in route if a in doors)
        travel([x]+path(route, end)+[x])
        if not missing():
            if len(doors) == 1:
                travel([x,y])
            else:
                start = y if end != y else z
                inside = path(tree(adj, doors[start], set(range(n))-set(comp)), doors[end])
                travel([x,start]+inside+[end,x])
    assert missing() and len(walk)-1 <= 2*n+2
    return walk, min(missing())


def replay(adj, k, labels, cert):
    walk, last = cert
    f = labels[:]
    assert f[walk[0]] is None
    for a, b in zip(walk, walk[1:]):
        assert b in adj[a] and {f[j] for j in adj[a]} == set(range(k))
        f[a], f[b] = f[b], None
    assert last in range(k) and all(f[j] != last for j in adj[walk[-1]])
    assert sorted(c for c in f if c is not None) == sorted(c for c in labels if c is not None)
    f[walk[-1]] = last
    if all(labels[v] is None or labels[v] != labels[w]
           for v, row in enumerate(adj) for w in row):
        assert all(f[v] != f[w] for v, row in enumerate(adj) for w in row)
    return f


def test(adj, k, samples=None):
    n = len(adj)
    rng = Random(42)
    count = longest = 0
    for v in range(n):
        stream = (product(range(k), repeat=n-1) if samples is None else
                  (rng.choices(range(k), k=n-1) for _ in range(samples)))
        for c in stream:
            f = list(c)
            f.insert(v, None)
            cert = solve(adj, k, f)
            replay(adj, k, f, cert)
            longest = max(longest, len(cert[0])-1)
            count += 1
    print(n, "vertices,", count, "positions checked, longest walk", longest)


if __name__ == "__main__":
    test([{j for j in range(6) if (i < 3) != (j < 3)} for i in range(6)], 3)
    test([{(i//3)*3+(i+1)%3, (i//3)*3+(i+2)%3, (i+3)%6} for i in range(6)], 3)
    test([{i^1, i^2, i^4} for i in range(8)], 3)
    # Two subdivided copies of K4 joined by a bridge.
    half = [{2,3,4},{2,3,4},{0,1,3},{0,1,2},{0,1}]
    bridge = half + [{j+5 for j in row} for row in half]
    bridge[4].add(9)
    bridge[9].add(4)
    test(bridge, 3)
    test([{(i+d)%12 for d in (-3,-1,1,3)} for i in range(12)], 4, 1000)
