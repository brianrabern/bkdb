"""The two-edge path case in TRIANGLE_CHANNELS.md. Python 3, no dependencies.

Each guard is normalized to target 2 with first colors 0,0,1. A path
is (first color, last color, middle vertex, tip). Vertex 0 is the demand.
A client is a path in another board whose small cut this guard blocks.
"""
from collections import Counter
from itertools import combinations_with_replacement, permutations

COLORS = range(3)
FIRST = (0, 0, 1)


def partitions(prefix=()):
    """Restricted growth strings on six positions; the demand is separate."""
    if len(prefix) == 6:
        yield prefix
    else:
        for v in range(1, max(prefix, default=0) + 2):
            yield from partitions(prefix + (v,))


def fits(own, clients=()):
    # Two slots at every vertex for each color. At the demand, both
    # active colors are reserved for this guard.
    used = Counter({(0, 0): 2, (0, 1): 2})
    for a, b, u, v in own + clients:
        used[u, a] += 1
        used[u, b] += 1
        used[v, b] += 1
    return max(used.values()) <= 2


def shapes(require_opposite=True):
    for i, j in combinations_with_replacement((0, 1), 2):
        for k in (0, 1):
            for s in partitions():
                paths = tuple(zip(FIRST, (i, j, k), s[::2], s[1::2]))
                if any(u == v for a, b, u, v in paths) or not fits(paths):
                    continue
                # Each path needs three opposite-color contacts from
                # another guard. Its own guard may occupy at most one.
                local = Counter()
                for a, b, u, v in paths:
                    local[u, a] += 1
                    local[u, b] += 1
                    local[v, b] += 1
                if not require_opposite or all(
                    local[u, 1-b] + local[v, 1-b] <= 1 for a, b, u, v in paths
                ):
                    yield paths


def candidates(paths):
    vertices = {0} | {w for a, b, u, v in paths for w in (u, v)}
    for x in (0, 1):
        for m, t in permutations(sorted(vertices), 2):
            # The only active color shared with the client's board is x.
            inside = {m, t}
            if all((a == x and (0 in inside) != (u in inside)) or
                   (b == x and (u in inside) != (v in inside))
                   for a, b, u, v in paths):
                for first in (2, x):
                    yield (first, 2, m, t, x)


def triples(paths):
    # Test multisets too, without assuming clients have distinct geometry.
    pool = list(candidates(paths))
    for size in (4, 3):
        for clients in combinations_with_replacement(pool, size):
            if fits(paths, tuple(c[:4] for c in clients)):
                if size == 4:
                    raise AssertionError(("four clients", paths, clients))
                yield clients


def sites(profile, perm=(0, 1, 2)):
    """The local records of a guard, one at each different vertex."""
    paths, clients = profile
    vertices = {0} | {w for a, b, u, v in paths for w in (u, v)}
    for w in sorted(vertices):
        supply, request = [], []
        if w == 0:
            supply.append(('D', perm[2], perm[0], perm[1]))
        for a, b, u, v in paths:
            if w in (u, v):
                supply.append(('M' if u == w else 'T', perm[2], perm[a], perm[b]))
        for a, b, u, v, x in clients:
            if w in (u, v):
                request.append(('M' if u == w else 'T', perm[1-x], perm[a], perm[b]))
        yield tuple(sorted(supply)), tuple(sorted(request))


def load(entries):
    counts = [0, 0, 0]
    for kind, _, a, b in entries:
        if kind == 'D':
            counts[a] += 2
            counts[b] += 2
        else:
            if kind == 'M':
                counts[a] += 1
            counts[b] += 1
    return tuple(counts)


def usable(records):
    """A necessary local condition. Match roles, forgetting guard identity.

    Complete a record by adding one record at a time. Any completion
    must supply a missing role, or request an unmatched supply. Every
    added record uses at least one of the six slots, so this terminates.
    """
    def complete(supply, request):
        have = Counter(e for e in supply if e[0] != 'D')
        want = Counter(request)
        missing = want - have
        if max(load(supply + tuple(missing.elements()))) > 2:
            return False
        if have == want:
            return True
        key = min(missing or have - want)
        for a, b in records:
            if key in (a if missing else b) and complete(supply + a, request + b):
                return True
        return False

    return {r for r in records if complete(*r)}


def check():
    own = list(shapes())
    profiles = [(paths, c) for paths in own for c in triples(paths)]
    print(len(own), "shapes;", len(profiles), "three-client profiles")
    print("Last colors:", sorted(Counter(tuple(b for _, b, _, _ in p)
                                         for p, _ in profiles).items()))
    while profiles:
        records = sorted({r for p in profiles for pi in permutations(COLORS)
                          for r in sites(p, pi)})
        good = usable(records)
        kept = [p for p in profiles if all(s in good for s in sites(p))]
        print(len(records), "records;", len(good), "usable;", len(kept), "profiles remain")
        if len(kept) == len(profiles):
            raise AssertionError(("survivor", kept[0]))
        profiles = kept


if __name__ == '__main__':
    check()
