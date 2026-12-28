"""First visits from docs/RAINBOW.md. Each returned switch changes one clique.
Input format as in reopen.py. Row numbers run from 0 to 2*len(boards)-1.
"""
from collections import deque
from itertools import chain, permutations
from random import Random

COLORS = range(4)
PERMS = tuple(permutations(COLORS))


def contacts(boards):
    incidence = [[] for _ in range(2 * len(boards))]
    for q, ports in enumerate(boards):
        assert len(ports) == 4 and all(len(port) == 2 for port in ports)
        assert len(set(chain.from_iterable(ports))) == 8
        for i, pair in enumerate(ports):
            for x in pair:
                assert 0 <= x < len(incidence)
                incidence[x].append((q, i))
    assert all(len(row) == 4 for row in incidence)
    return incidence


def legal(ports, f):
    return [p for p in PERMS if all(f[x] != p[i] for i in COLORS for x in ports[i])]


def walls(boards, f):
    return {q for q, ports in enumerate(boards) if any(
        all(f[x] == a for i in COLORS if i != j for x in ports[i])
        for j in COLORS for a in COLORS)}


def replay(boards, start, steps):
    incidence = contacts(boards)
    p = list(start)
    assert len(p) == len(boards) and all(pi in PERMS for pi in p)

    def seen():
        return [{p[q][i] for q, i in row} for row in incidence]

    a = seen()
    assert sum(len(s) == 4 for s in a) == 1
    for q, pi in steps:
        assert pi in PERMS and p[q] != pi
        p[q] = pi
        b = seen()
        assert sum(len(s | t) == 4 for s, t in zip(a, b)) <= 2
        assert sum(len(t) == 4 for t in b) <= 1
        a = b
    assert all(len(s) < 4 for s in a)


def first_visits(boards, start, assignment=None):
    """Return a checked sequence of (clique, new permutation), or None
    if the slide search stalls. Stalling does not prove impossibility.
    """
    incidence = contacts(boards)
    assert len(start) == len(boards) and all(p in PERMS for p in start)
    allowed = [set(COLORS) - {start[q][i] for q, i in row} for row in incidence]
    root, = (x for x, a in enumerate(allowed) if not a)
    f = list(assignment) if assignment is not None else [min(a, default=None) for a in allowed]
    assert len(f) == len(allowed) and f[root] is None
    assert all(x == root or f[x] in a for x, a in enumerate(allowed))
    initial = [legal(ports, f) for ports in boards]
    queue = deque([(root, f, list(start), [])])
    processed = set()
    while queue:
        x, g, p, steps = queue.popleft()
        if len({p[q][i] for q, i in incidence[x]}) < 4:
            replay(boards, start, steps)
            return steps
        for q, i in incidence[x]:
            for pi in legal(boards[q], g):
                if pi[i] != p[q][i]:
                    result = steps + [(q, pi)]
                    replay(boards, start, result)
                    return result
        for q, i in incidence[x]:
            if q in processed:
                continue
            processed.add(q)
            a = p[q][i]
            ports = boards[q]
            assert all(g[v] == f[v] for pair in ports for v in pair if v != x)
            for j, pair in enumerate(ports):
                if len({pi[j] for pi in initial[q]}) < 2:
                    continue
                exits = [v for v in pair if f[v] == a]
                if len(exits) != 1:
                    continue
                y, = exits
                h, r = g.copy(), p.copy()
                h[x], h[y] = a, None
                r[q] = next(pi for pi in legal(ports, h) if pi[j] == a)
                queue.append((y, h, r, steps + [(q, r[q])]))
    assert len(walls(boards, f)) >= 2
    return None


def planted(seed):
    """Four different fixed vetoes at the blank. Complete the other
    incidences in three rounds, with three extra rows.
    """
    rng = Random(seed)
    f = [None]
    boards = []
    for a in COLORS:
        rest = sorted(set(COLORS) - {a})
        k = len(f)
        f.extend([rest[0], a, rest[0], a, rest[1], a, rest[2]])
        boards.append(((0, k), (k+1, k+2), (k+3, k+4), (k+5, k+6)))
    f.extend([0, 1, 2])
    # 28 old rows have three free incidences each, three new ones have four.
    # Partitions into twelve boards use each old row three times.
    free = list(range(1, 29)) * 3 + list(range(29, 32)) * 4
    for _ in range(300):
        # Put successive copies into distinct buckets of equal size.
        order = list(range(1, 32))
        rng.shuffle(order)
        entries = [x for x in order for _ in range(free.count(x))]
        extra = []
        for q in range(12):
            group = entries[q::12]
            rng.shuffle(group)
            ports = tuple(zip(group[::2], group[1::2]))
            if not legal(ports, f):
                break
            extra.append(ports)
        if len(extra) == 12:
            boards += extra
            return boards, [legal(ports, f)[0] for ports in boards], f
    raise AssertionError(seed)


def prepare_layers(boards, start, rows, goal):
    """Apply the known full assignment from the leaves inward.
    Only the cliques incident with the row being changed can move.
    """
    incidence = contacts(boards)
    f, p, steps = rows.copy(), list(start), []
    for x in reversed(range(len(f))):
        if f[x] == goal[x]:
            continue
        f[x] = goal[x]
        for q, i in incidence[x]:
            if p[q][i] == f[x]:
                p[q] = legal(boards[q], f)[0]
                steps.append((q, p[q]))
    replay(boards, start, steps)
    return steps


if __name__ == "__main__":
    from reopen import family
    from collections import Counter

    lengths = Counter()
    for seed in range(100):
        boards, start, f = planted(seed)
        path = first_visits(boards, start, f)
        lengths[len(path) if path is not None else None] += 1
    print("Planted instances, length counts", lengths)
    for depth in (0, 1):
        boards, rows, perms = family(depth)
        for color, p in zip(rows[:2], perms[:2]):
            color[color.index(0)] = None
            steps = first_visits(boards, p, color)
            detour = prepare_layers(boards, p, color, rows[2])
            print("Layer", depth, "walls", len(walls(boards, color)), "first visits",
                  None if steps is None else len(steps), "prepared switches", len(detour))
