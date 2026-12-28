"""Check the two repair schedules from docs/WIDTH.md on the master copy.
The other seven copies use shifts of the grid solution throughout.
"""
from itertools import chain, permutations, product

C = range(4)
PERMS = list(permutations(C))


def verify(n, depth):
    assert n >= 2 and depth >= 0
    old, boards, helpers = [0, 1], [], []

    def new(c, helper=True):
        v = len(old)
        old.append(c)
        if helper:
            helpers.append(v)
        return v

    def pair(c):
        return new(c), new(c)

    cells = list(product(range(n), repeat=2))
    east = {p: new(0, False) for p in cells}
    south = {p: new(1, False) for p in cells}
    top = (new(1, False), new(1, False))
    wires = set(range(2, len(old)))
    moving = pair(1)
    for d in C:
        if d == 1:
            boards.append(((0, new(0)), (1, new(0)), top, moving))
        else:
            boards.append(((0, 1), pair(d), pair(d), pair(d)))
    for i, j in cells:
        h = east[i, j-1] if j else new(2)
        v = south[i-1, j] if i else (top[j] if j < 2 else new(2))
        boards.append(((h, east[i, j]), (v, south[i, j]), (new(0), new(1)), (new(0), new(1))))

    def guard(v, d, mate):
        q = ((v, new(mate)), pair(d), pair(d), pair(d))
        boards.append(q)
        return q[1]

    for w in sorted(wires):
        guard(w, 2, 0)
        guard(w, 3, 0)
    for i in range(n):
        guard(east[i, n-1], 2, 0)
        guard(south[n-1, i], 2, 0)

    # Only children that must move are recorded in the repair tree.
    target = dict.fromkeys(moving, 0)
    children = {}
    for _ in range(depth):
        parents, helpers = helpers, []
        for v in parents:
            for d in C:
                if d != old[v]:
                    z = guard(v, d, old[v])
                    if target.get(v) == d:
                        children[v] = z
                        target.update(dict.fromkeys(z, old[v]))
    incident = [[] for _ in old]
    for q in boards:
        assert len(q) == 4 and all(len(port) == 2 for port in q)
        assert len(set(chain.from_iterable(q))) == 8
        for w in chain.from_iterable(q):
            incident[w].append(q)
    leaves = set(helpers)
    assert all(len(qs) == (1 if v in leaves else 4) for v, qs in enumerate(incident))

    # Each leaf gets three copies of the same cap. At port i the
    # two rows are copies 2i and 2i+1, shifted by i except in copy 0.
    for a, b in {(old[w], target.get(w, old[w])) for w in leaves}:
        gap = next(c for c in C if c not in (a, b))
        for value in (a, b):
            colors = [value] + [(a + i//2) % 4 for i in range(1, 8)]
            assert all(c != (gap+i//2) % 4 for i, c in enumerate(colors))
    assert 4 * (8 * len(old)) == 8 * (8 * len(boards) + 3 * len(leaves))

    def legal(q):
        return any(all(row[w] != p[i] for i, port in enumerate(q) for w in port)
                   for p in PERMS)

    def edit(changes):
        nonlocal count, peak
        if len(changes) == 2:
            a, b = changes
            assert row[a] is None and changes[a] is not None
            assert row[b] is not None and changes[b] is None
        else:
            assert len(changes) == 1
        for w, value in changes.items():
            count += (value is None) - (row[w] is None)
            row[w] = value
        peak = max(peak, count)
        assert all(legal(q) for w in changes for q in incident[w])

    def prepare(w):
        for v in children.get(w, ()):
            prepare(v)
        edit({w: target[w]})

    for hole in (0, 1):
        for sweep in (True, False):
            row = old.copy()
            row[:2] = [hole, 1-hole]
            assert [w for i, port in enumerate(boards[0]) for w in port if row[w] == i] == [hole]
            row[hole] = None
            count = peak = 1
            assert all(legal(q) for q in boards)
            if sweep:
                edit({top[1]: None})
                edit({hole: 1, top[0]: None})
                for i, j in cells:
                    incoming = []
                    if i:
                        incoming.append(south[i-1, j])
                    if j:
                        incoming.append(east[i, j-1])
                    if i == 0 and j < 2:
                        incoming.append(top[j])
                    a, b = east[i, j], south[i, j]
                    edit({b: None})
                    x = incoming.pop()
                    edit({x: 1-old[x], a: None})
                    for v in incoming:
                        edit({v: 1-old[v]})
                    if i == n-1:
                        edit({b: 0})
                    if j == n-1:
                        edit({a: 1})
                assert peak <= n+2
                assert {w for w in range(2, len(row)) if row[w] != old[w]} == wires
                width = peak
            else:
                for w in moving:
                    prepare(w)
                edit({hole: 1})
                assert peak == 1 and len(target) == 2**(depth+2)-2
            assert count == 0 and row[:2] == [1, 1]
    return 8 * len(old), width, len(target)


if __name__ == "__main__":
    for size, k in [(2, 0), (2, 1), (2, 2), (2, 3), (3, 1), (5, 1), (10, 0)]:
        lows, peak, cost = verify(size, k)
        print(f"N={size} depth={k} lows={lows} sweep={peak} detour changes={cost}")
