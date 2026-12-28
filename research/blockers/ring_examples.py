"""Two structural limits to coloring high triangles first. Python 3, no -O."""
from collections import Counter
from itertools import combinations, permutations, product

A, B = tuple(range(3)), tuple(range(3, 6))
ROWS = (
    ((0, 0), (0, 1), (1, 2)),
    ((0, 2), (2, 0), (2, 1)),
    ((1, 0), (1, 1), (2, 2)),
)


def check(n, edges, single):
    edges = [tuple(sorted(e)) for e in edges]
    assert len(set(edges)) == len(edges) and all(x < y for x, y in edges)
    assert Counter(x for e in edges for x in e) == {x: 5 if x < 6 else 4 for x in range(n)}
    nodes = set(range(n))
    nbr = {x: set() for x in nodes}
    for u, v in edges:
        nbr[u].add(v)
        nbr[v].add(u)
    assert all(not all(set(s) - {x} <= nbr[x] for x in s) for s in combinations(nodes, 5))
    assert single == all(len(nbr[x].intersection(q)) <= 1 for x in range(6, n) for q in (A, B))
    for size in range(3):
        for cut in combinations(nodes, size):
            left = nodes.difference(cut)
            seen = {min(left)}
            todo = list(seen)
            while todo:
                nxt = nbr[todo.pop()].intersection(left) - seen
                todo.extend(nxt)
                seen.update(nxt)
            assert seen == left
    print(f"{n} vertices, {len(edges)} edges, 3-connected, single contact = {single}")


def cycle():
    edges = list(combinations(A, 2)) + list(combinations(B, 2))
    for t, rows in enumerate(ROWS):
        lows = range(6 + 3*t, 9 + 3*t)
        edges.extend(combinations(lows, 2))
        for x, (i, j) in zip(lows, rows):
            edges.extend(((x, A[i]), (x, B[j])))
    check(15, edges, True)
    assert set(sum(ROWS, ())) == set(product(A, repeat=2))
    for p in permutations(A):
        # Every matching of equal colors extends to a permutation.
        assert not all(any(p[i] == j for i, j in rows) for rows in ROWS)
    triples = list(permutations(range(4), 3))
    for a, b in product(triples, repeat=2):
        for rows in ROWS:
            assert any(all(c not in (a[i], b[j]) for c, (i, j) in zip(low, rows))
                       for low in triples)
    print("No simultaneous agreements. Every proper coloring of the highs extends.")


def parallel():
    edges = list(combinations(A, 2)) + list(combinations(B, 2))
    for x in range(6, 12, 2):
        edges.append((x, x+1))
        edges.extend((x, y) for y in A)
        edges.extend((x+1, y) for y in B)
    check(12, edges, False)
    triples = list(permutations(range(4), 3))
    for a, b in product(triples, repeat=2):
        x, = set(range(4)).difference(a)
        y, = set(range(4)).difference(b)
        assert (x != y) == (len(set(a+b)) == 4)
    print("The highs must use all four colors.")


if __name__ == "__main__":
    cycle()
    parallel()
