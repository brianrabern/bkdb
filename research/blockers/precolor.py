"""Sufficient test from docs/SIX_DOORS.md, §6. Only uses the standard library."""
from collections import Counter, defaultdict

COLORS = set(range(4))


def extends(rows, fixed):
    """Each row maps its cliques to port numbers. fixed maps cliques to permutations.
    True certifies extension by the list theorem. False is inconclusive.
    """
    assert all(len(p) == 4 and set(p) == COLORS for p in fixed.values())
    assert all(len(row) <= 4 and set(row.values()) <= COLORS for row in rows)
    assert all(v <= 2 for v in Counter(e for row in rows for e in row.items()).values())
    at = defaultdict(list)
    active = {}
    short = set()
    for i, row in enumerate(rows):
        seen = [fixed[q][port] for q, port in row.items() if q in fixed]
        if len(set(seen)) < len(seen):
            continue
        if len(seen) == 4:
            return False
        if len(seen) >= 2:
            short.add(i)
        active[i] = row.keys() - fixed.keys()
        for q in active[i]:
            at[q].append(i)
            if len(at[q]) > 6:
                return False
    remaining = set(active)
    while remaining:
        stack = [remaining.pop()]
        count = 0
        while stack:
            i = stack.pop()
            count += i in short
            if count > 1:
                return False
            for q in active[i]:
                for j in at[q]:
                    if j in remaining:
                        remaining.remove(j)
                        stack.append(j)
    return True


def saturated(m):
    assert m >= 3
    rows = []
    for i in range(m):
        j, k = (i + 1) % m, (i + 2) % m
        for a in (0, 1):
            rows.extend([{i: a, j: a, k: 2, i+m: 3},
                         {i: 3, i+m: a, j+m: 1-a, k+m: 2}])
    assert len(rows) == 4*m and all(len(r) == 4 for r in rows)
    assert Counter(e for r in rows for e in r.items()) == {
        (q, p): 2 for q in range(2*m) for p in COLORS}
    return rows, {i: tuple(range(4)) for i in range(m)}


if __name__ == '__main__':
    for size in [3, 4, 5, 20, 100, 1000]:
        rows, colors = saturated(size)
        assert not extends(rows, {})
        assert extends(rows, colors)
        print(2*size, "fully occupied cliques,", len(rows), "lows, extension certified")
    fixed = {i: tuple(range(4)) for i in range(4)}
    assert not extends([{i: i for i in range(4)}], fixed)
    assert extends([{0: 0, 1: 1, 2: 2, 5: 0}, {2: 0, 3: 1, 6: 1}], fixed)
    assert not extends([{0: 0, 1: 1, 2: 2, 5: 0}, {2: 0, 3: 1, 5: 1}], fixed)
