"""Build the version of docs/REOPEN.md with distinct low neighborhoods."""
from itertools import chain, permutations

COLORS = range(4)


def family(depth):
    """Return cliques, three low colorings and three lists of port permutations."""
    if depth < 0:
        raise ValueError("depth must be nonnegative")
    old = [0, 1]
    goal = [1, 1]
    boards = []

    def fresh(color, new=None):
        old.append(color)
        goal.append(color if new is None else new)
        return len(old) - 1

    def pair(color, new=None):
        return fresh(color, new), fresh(color, new)

    for color in COLORS:
        if color == 1:
            boards.append(((0, fresh(0)), (1, fresh(0)), pair(1, 0), pair(1)))
        else:
            boards.append(((0, 1), pair(color), pair(color), pair(color)))
    boundary = range(2, len(old))
    for _ in range(depth):
        first = len(old)
        for v in boundary:
            for d in COLORS:
                if d == old[v]:
                    continue
                # Only a parent changing to d requires a new pair to move.
                new = old[v] if d == goal[v] else d
                boards.append(((v, fresh(old[v])), pair(d, new), pair(d), pair(d)))
        boundary = range(first, len(old))

    n = len(old)
    piece = boards.copy()
    left = old.copy()
    right = [1, 0] + old[2:]
    full = goal.copy()
    for i in range(1, 8):
        shift = [(c + i // 2) % 4 for c in goal]
        for rows in (left, right, full):
            rows.extend(shift)
        for q in piece:
            boards.append(tuple((u + n*i, v + n*i) for u, v in q))
    for v in boundary:
        q = tuple((v + 2*i*n, v + (2*i+1)*n) for i in COLORS)
        boards.extend([q] * 3)

    def witness(q, colors):
        return next(p for p in permutations(COLORS)
                    if all(colors[v] != p[i] for i, port in enumerate(q) for v in port))

    rows = left, right, full
    witnesses = [[tuple(COLORS) if i == 0 else witness(q, colors)
                  for i, q in enumerate(boards)] for colors in rows]
    return boards, rows, witnesses


def verify(depth):
    boards, rows, witnesses = family(depth)
    left, right, full = rows
    neighbors = [[] for _ in left]
    for j, q in enumerate(boards):
        assert len(q) == 4 and all(len(port) == 2 for port in q)
        assert len(set(chain.from_iterable(q))) == 8
        for i, port in enumerate(q):
            for v in port:
                neighbors[v].append((j, i))
    assert all(len(n) == 4 for n in neighbors)
    assert len(set(map(tuple, neighbors))) == len(left)
    for colors, perms, expect in zip(rows, witnesses, [{(0, 0)}, {(0, 1)}, set()]):
        assert len(perms) == len(boards)
        assert all(sorted(p) == list(COLORS) for p in perms)
        assert {(j, v) for v, ns in enumerate(neighbors) for j, i in ns
                if colors[v] == perms[j][i]} == expect
    assert [v for v in range(len(left)) if left[v] != right[v]] == [0, 1]
    cost = sum(a == b and a != c for a, b, c in zip(left, right, full))
    assert cost == 2 ** (depth + 2) - 2
    return len(left), len(boards), cost


if __name__ == "__main__":
    for k in range(3):
        n, m, cost = verify(k)
        print(f"depth {k}: {n} lows, {m} cliques, {cost} old agreements changed")
