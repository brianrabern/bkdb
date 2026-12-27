"""Exhaustive local checks for docs/SIX_DOORS.md, using only permutations."""
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import defaultdict

colors = range(4)
orders = list(permutations(colors))


def check(shape):
    ports = tuple(i for i, n in enumerate(shape) for _ in range(n))
    slots = range(len(ports))
    singles = [j for j in slots if shape[ports[j]] == 1]
    star = all(shape)
    paired = shape == (0, 2, 2, 2)
    failed = []
    for c in product(colors, repeat=len(ports)):
        # Direct test for existence of a high permutation.
        if any(all(p[i] != a for i, a in zip(ports, c)) for p in orders):
            continue
        failed.append(c)
    bad = set(failed)
    if not (star or paired):
        assert not bad
        return 0
    assert len(singles) >= 2 if star else len(singles) == 0
    for c in product(colors, repeat=len(ports)):
        sides = [{c[j] for j in slots if ports[j] == i} for i in colors]
        if star:
            assert (c in bad) == bool(set.intersection(*sides))
        else:
            assert (c in bad) == (sides[1] == sides[2] == sides[3] and len(sides[1]) == 2)
    for c in failed:
        for i in slots:
            options = [b for b in colors if c[:i]+(b,)+c[i+1:] not in bad]
            assert len(options) in (0, 3)  # at most one prohibited color if extendible
            if paired or i in singles:
                assert len(options) == 3
            if star and options:
                assert all(c[j] == c[i] for j in singles)
            if star and len(singles) == 2 and i in singles:
                for a, b in combinations(slots, 2):
                    if ports[a] == ports[b]:
                        assert c[i] in (c[a], c[b])
            if paired:
                for a, b in combinations(slots, 2):
                    if ports[a] == ports[b] != ports[i]:
                        assert c[i] in (c[a], c[b])
    if paired:
        for i, j in permutations(slots, 2):
            if ports[i] == ports[j]:
                continue
            readings = defaultdict(set)
            for c in failed:
                readings[tuple(c[t] for t in slots if t not in (i, j))].add(c[j])
            assert all(len(v) == 1 for v in readings.values())
    return len(bad)


def boundary():
    """Same shape and starting blank, different legal destinations."""
    ports = (0, 0, 1, 1, 2, 2, 3)

    def legal(c):
        return any(all(p[i] != a for i, a in zip(ports, c)) for p in orders)

    def change(c, i, t):
        return legal(c[:i] + (t,) + c[i+1:])

    a = (0, 1, 0, 1, 0, 1, 2)
    b = (0, 1, 0, 2, 0, 3, 0)
    for f in (a, b):
        assert not legal(f) and change(f, 0, 3)
    assert change(a, 1, 3) and not any(change(a, 6, t) for t in colors)
    assert change(b, 6, 1) and not any(change(b, 1, t) for t in colors)


if __name__ == "__main__":
    boundary()
    total = 0
    for shape in combinations_with_replacement(range(3), 4):
        if sum(shape) <= 6:
            failures = check(shape)
            total += 4**sum(shape)
            print(shape, failures, "forbidden assignments")
    print("Checked", total, "assignments")
