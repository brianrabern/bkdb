"""Direct enumeration for docs/PAIR_CLOSURE.md. Python 3, no packages."""
from itertools import combinations, product


def check(name, h, n, edges, critical=False):
    # Vertices below h are the highs. Coloring is tested by backtracking,
    # independently of degree lists, tilings, or palette equations.
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    assert all(len(adj[x]) == 5 if x < h else len(adj[x]) <= 4 for x in range(n))
    left = set(range(h, n))
    pieces = []
    while left:
        u = {min(left)}
        while True:
            more = set().union(*(adj[v] for v in u)) & left
            if more <= u:
                break
            u.update(more)
        left -= u
        pieces.append(sorted(u))
    touch = [sorted({y for x in u for y in adj[x] if y < h}) for u in pieces]
    bill = [sum(y < h for x in u for y in adj[x]) for u in pieces]

    def extends(u, f):
        if not u:
            return True
        x = max(u, key=lambda v: len(adj[v] & f.keys()))
        rest = u - {x}
        return any(extends(rest, {**f, x: c})
                   for c in set(range(4)) - {f[y] for y in adj[x] if y in f})

    def masks(i):
        u, t = pieces[i], touch[i]
        ok = set()
        for a in product(range(4), repeat=len(t)):
            if extends(set(u), dict(zip(t, a))):
                ok.add(a)
        # Group by the unordered pair allowed at every contact. Each bad
        # set must equal its two-coordinate closure, including repeated uses.
        for mask in (1, 2, 3):
            groups = {}
            for a in product(range(4), repeat=len(t)):
                groups.setdefault(tuple(min(v, v ^ mask) for v in a), []).append(a)
            for group in groups.values():
                bad = set(group) - ok
                pairs = list(combinations(range(len(t)), 2))
                projections = [{(a[j], a[k]) for a in bad} for j, k in pairs]
                for a in group:
                    if a in ok and bad:
                        assert any((a[j], a[k]) not in p for (j, k), p in zip(pairs, projections))
        return ok

    tables = [masks(i) for i in range(len(pieces))]
    counts = [0] * (len(pieces) + 1)
    for a in product(range(4), repeat=h):
        if any(a[x] == a[y] for x in range(h) for y in adj[x] if y < x):
            continue
        fails = [i for i, t in enumerate(touch) if tuple(a[y] for y in t) not in tables[i]]
        if not fails:
            counts[0] += 1
        if len(fails) == 1:
            counts[1 + fails[0]] += 1
    assert critical == (counts[0] == 0)
    if not critical:
        assert counts[0]**3 >= 2**h
    else:
        assert all(extends(set(range(n)) - {v}, {}) for v in range(n))
    for i, b in enumerate(bill):
        assert (counts[0] + counts[i+1])**3 >= 2**(h + b)
    print(name, 'extend', counts[0], 'boundary / after deletion',
          [(b, counts[0] + c) for b, c in zip(bill, counts[1:])])
    return counts[0]


def clique(*vs):
    return list(combinations(vs, 2))


def four_contacts():
    # No parity check of weight two can protect both solutions.
    first, second = (0, 0, 2, 3), (0, 1, 2, 2)
    def safe(check):
        def passes(bits):
            return sum(bits[j] for j in check) % 2 == 0
        return (passes(tuple(x ^ y for x, y in zip(first, second))) and
                all(len({x ^ v for x, v in zip(first, bits)}) < 4
                    for bits in product(range(2), repeat=4) if passes(bits)))
    assert not any(safe(t) for t in combinations(range(4), 2))
    assert safe(range(4))


def main():
    four_contacts()
    check('Ore', 2, 9, clique(2, 3, 4, 5) + clique(6, 7, 8)
          + [(v, 0 if v < 4 else 1) for v in range(2, 6)]
          + list(product(range(2), range(6, 9))), True)
    k4 = clique(0, 1, 2, 3)
    check('X', 4, 9, k4 + clique(4, 5, 6) + clique(6, 7, 8)
          + list(product([0, 1], [4, 5])) + list(product([2, 3], [7, 8])), True)
    check('Gamma', 4, 10, k4 + clique(4, 5, 6, 7) + [(0, 4), (0, 5), (6, 8), (7, 9)]
          + list(product([1, 2, 3], [8, 9])), True)
    tri = clique(0, 1, 2) + clique(3, 4, 5)
    for i in range(3):
        x = 6 + 2*i
        tri += [(x, x+1)] + [(x if j < 4 and j != i else x+1, j) for j in range(6)]
    assert check('two triangles', 6, 12, tri) == 432
    # A connected family. Each low four forces neighboring highs to differ.
    for k in range(3, 8):
        ring = []
        for i in range(k):
            x = k + 5*i
            ring += clique(*range(x, x+4)) + [(i, x), (i, x+1), (i, x+4),
                ((i+1) % k, x+2), ((i+1) % k, x+3)]
        assert check(f'ring {k}', k, 6*k, ring) == 3**k + 3*(-1)**k


if __name__ == '__main__':
    main()
