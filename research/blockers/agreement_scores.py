"""Exact agreement scores for Gallai trees. Python 3, standard library only.

Each block is a tuple of low vertices, in cyclic order for a long odd
cycle. A contact list gives the high neighbors of one low vertex.
Scores are expanded as a constant plus signed integer multiples of
pairwise color agreements, with no high coloring fixed during expansion.
"""
from collections import Counter
from itertools import combinations, permutations, product


def eliminate(blocks, contacts, reverse=False):
    # A vector expression a*1 + sum b_i e_{color(i)}.  -1 means the
    # all-ones vector, and high vertices have nonnegative indices.
    def difference(a, b):
        out = a.copy()
        out.subtract(b)
        return out

    def weight(a):
        return sum(a.values()) + 3*a[-1]

    palettes = []

    degrees = [len(b)-1 if len(b) <= 4 else 2 for b in blocks]
    residual = []
    for i, neighbors in enumerate(contacts):
        assert all(j >= 0 for j in neighbors)
        assert len(neighbors) == len(set(neighbors))
        assert len(neighbors) + sum(d for b, d in zip(blocks, degrees) if i in b) == 4
        residual.append(difference(Counter({-1: 1}), Counter(neighbors)))
    left = set(range(len(blocks)))
    while left:
        pivots = [(i, j) for i in range(len(contacts))
                  if len(js := [j for j in left if i in blocks[j]]) == 1
                  for j in js]
        i, j = (max if reverse else min)(pivots)
        y = residual[i]
        assert weight(y) == degrees[j]
        palettes.append((degrees[j], y))
        for v in blocks[j]:
            residual[v] = difference(residual[v], y)
        left.remove(j)
    for r in residual:
        assert weight(r) == 0
    return palettes, residual


def compile_score(blocks, contacts, reverse=False):
    result = Counter()

    def square(a):
        # The key () denotes the constant coefficient.
        result[()] += 4*a[-1]**2
        ids = [i for i in a if i >= 0 and a[i]]
        for i in ids:
            result[()] += a[i]**2 + 2*a[i]*a[-1]
        for i, j in combinations(sorted(ids), 2):
            result[i, j] += 2*a[i]*a[j]

    palettes, residual = eliminate(blocks, contacts, reverse)
    for d, y in palettes:
        square(y)
        result[()] -= d
    for r in residual:
        square(r)
    return {k: v for k, v in result.items() if v}


def polynomial_opens(data, high):
    """Compute coefficients of the label polynomials, without numeric
    specialization. Expand the signed generating function through degree 3.
    """
    from math import factorial, prod
    from itertools import combinations_with_replacement

    def counts(a):
        b = [a[-1]]*4
        for i, n in a.items():
            if i >= 0:
                b[high[i]] += n
        return b

    def choose(n, j):
        return prod(n-i for i in range(j)) // factorial(j)

    palettes, residual = data
    if any(any(counts(r)) for r in residual):
        return True
    for d, y in palettes:
        a = counts(y)
        if d == 3:
            a, d = [1-x for x in a], 1
        for labels in combinations_with_replacement(range(4), d+1):
            if all(choose(a[i], k) for i, k in Counter(labels).items()):
                return True
    return False


def evaluate(score, high):
    return score.get((), 0) + sum(w for ij, w in score.items()
                                if ij and high[ij[0]] == high[ij[1]])


def direct(blocks, contacts, high):
    """Independent check by ordinary list-coloring backtracking."""
    adj = [set() for _ in contacts]
    for b in blocks:
        edges = combinations(b, 2) if len(b) <= 4 else zip(b, b[1:]+b[:1])
        for i, j in edges:
            adj[i].add(j)
            adj[j].add(i)
    lists = [set(range(4)) - {high[x] for x in row} for row in contacts]

    def color(todo, assigned):
        if not todo:
            return True
        i = min(todo, key=lambda j: len(lists[j] - {assigned.get(k) for k in adj[j]}))
        allowed = lists[i] - {assigned.get(k) for k in adj[i]}
        return any(color(todo-{i}, {**assigned, i: c}) for c in allowed)
    return color(set(range(len(contacts))), {})


def trials(name, blocks, contacts):
    scores = [compile_score(blocks, contacts, rev) for rev in [False, True]]
    tests = [eliminate(blocks, contacts, rev) for rev in [False, True]]
    h = 1+max(j for row in contacts for j in row)
    good = 0
    for high in product(range(4), repeat=h):
        ok = direct(blocks, contacts, high)
        good += ok
        for score, data in zip(scores, tests):
            assert polynomial_opens(data, high) == ok, (name, high, data)
            v = evaluate(score, high)
            assert v >= 0 and (v > 0) == ok, (name, high, v, ok)
    print(f'{name}: {good}/{4**h} extend')
    return 4**h


def two_triangles():
    from ring_examples import ROWS
    graphs = {
        'no simultaneous agreements': [
            ([(0, 1, 2)], [(a, 3+b) for a, b in rows]) for rows in ROWS],
        'complementary contacts': [
            ([(0, 1)], [tuple(j for j in range(3) if j != i)+(3,), (i, 4, 5)])
            for i in range(3)]
    }
    perms = list(permutations(range(4), 3))
    for name, pieces in graphs.items():
        scores = [compile_score(b, c) for b, c in pieces]
        good = 0
        for a, b in product(perms, repeat=2):
            high = a+b
            ok = all(direct(*piece, high) for piece in pieces)
            assert ok == all(evaluate(s, high) > 0 for s in scores)
            good += ok
        print(f'{name}: {good}/576 extend')
        assert good == (576 if name.startswith('no') else 432)


def no_cubic_shortcut():
    # In a low triangle, the cubic test at a pivot with two high
    # neighbors is nonzero exactly when their colors agree.
    from ring_examples import ROWS
    perms = list(permutations(range(4), 3))
    masks = {}
    for rows in ROWS:
        for i, j in rows:
            masks[i, j] = {k for k, (a, b) in enumerate(product(perms, repeat=2))
                           if a[i] == b[j]}
    for choices in product(*ROWS):
        assert all(masks[p] for p in choices)
        assert not set.intersection(*(masks[p] for p in choices))
    print('All 27 products of the three cubic tests vanish on all 576 assignments')


def main():
    n = sum(trials(*case) for case in [
        ('singleton', [], [(0, 1, 2, 3)]),
        ('identical triples', [(0, 1)], [(0, 1, 2), (0, 1, 2)]),
        ('edge', [(0, 1)], [(0, 1, 2), (3, 4, 5)]),
        ('four', [(0, 1, 2, 3)], [(0,), (1,), (2,), (3,)]),
        ('triangle', [(0, 1, 2)], [(0, 1), (2, 3), (4, 5)]),
        ('odd cycle', [(0, 1, 2, 3, 4)], [(i, (i+1) % 5) for i in range(5)]),
        ('path', [(0, 1), (1, 2), (2, 3)], [(0, 1, 2), (2, 3), (3, 4), (1, 4, 5)]),
        ('two triangles', [(0, 1, 2), (2, 3, 4)], [(0, 1), (2, 3), (), (0, 4), (1, 5)]),
        ('four and bridge', [(0, 1, 2, 3), (3, 4)], [(0,), (1,), (2,), (), (3, 4, 5)]),
        ('branch', [(0, 1), (0, 2), (0, 3)], [(0,), (1, 2, 3), (1, 4, 5), (2, 3, 5)])
    ])
    print(f'{n} individual assignments, each with two elimination orders')
    two_triangles()
    no_cubic_shortcut()


if __name__ == '__main__':
    main()
