"""Finite part of docs/PRIVATE_TRIPLES.md. Python 3.10+, no dependencies.

A row is a triple of distinct groups. Its three ports must not see all three
colors. Output: groups, rows, incidence orbits, port assignments checked.
"""
from collections import Counter
from functools import cache
from itertools import combinations, groupby, permutations, product
from math import factorial, prod

PERMS = list(permutations(range(3)))


@cache
def ports(d):
    """Partition d occurrences into up to three unlabeled cells of size <=2."""
    # Three occurrences require all three ports by minimum degree.
    if d == 3:
        return [(0, 1, 2)]
    return [s for s in product(range(3), repeat=d)
            if all(x <= 1 + max(s[:i], default=-1) for i, x in enumerate(s))
            and all(s.count(x) <= 2 for x in range(3))]


@cache
def ordered_count(ds):
    """Independent count of row sequences on labeled groups of fixed degrees."""
    if not any(ds):
        return 1
    total = 0
    for row in combinations([i for i, d in enumerate(ds) if d], 3):
        new = tuple(sorted(d - (i in row) for i, d in enumerate(ds)))
        total += ordered_count(new)
    return total


def instances(t, p, target):
    """Sorted multisets, modulo relabeling. Check each degree sequence."""
    rows = list(combinations(range(t), 3))
    deg = [0] * t
    # A sorted prefix of a least multiset must itself be least: sorting
    # in the remaining rows can only decrease its image lexicographically.
    # Precompute row relabelings for the fixed degree searches.
    tables = []
    if target:
        index = {r: i for i, r in enumerate(rows)}
        blocks = [list(v) for _, v in groupby(range(t), target.__getitem__)]
        for parts in product(*(permutations(b) for b in blocks)):
            perm = sum(parts, ())
            tables.append([index[tuple(sorted(perm[v] for v in r))] for r in rows])

    def extend(k, prev, prefix):
        if target:
            lo = rows[prev][0]
            if any(not 0 <= target[j] - deg[j] <= (0 if j < lo else k)
                   for j in range(t)):
                return
            if len(prefix) in (1, 3, 6):
                ids = [index[r] for r in prefix]
                if any(sorted(tab[i] for i in ids) < ids for tab in tables):
                    return
        if not k:
            yield tuple(prefix)
            return
        for i in range(prev, len(rows)):
            r = rows[i]
            if any(deg[v] == 6 for v in r):
                continue
            for v in r:
                deg[v] += 1
            # Degrees are descending at completion. A future row can
            # increase each degree by one, and none below r[0].
            b = 3
            for j in reversed(range(t)):
                b = max(b, deg[j])
                if deg[j] + (0 if j < r[0] else k-1) < b:
                    break
            else:
                yield from extend(k-1, i, prefix+[r])
            for v in r:
                deg[v] -= 1

    counts = Counter()
    for rr in extend(p, 0, []):
        ds = tuple(sum(x in r for r in rr) for x in range(t))
        blocks = [list(v) for _, v in groupby(range(t), ds.__getitem__)]

        if tables:
            ids = [index[r] for r in rr]
            images = (sorted(tab[i] for i in ids) for tab in tables)
            ref = ids
        else:
            def rename(pm):
                return tuple(sorted(tuple(sorted(pm[x] for x in r)) for r in rr))
            images = (rename(sum(parts, ())) for parts in
                      product(*(permutations(b) for b in blocks)))
            ref = rr

        aut = 0
        for renamed in images:
            if renamed < ref:
                break
            aut += renamed == ref
        else:
            orbit = prod(factorial(len(b)) for b in blocks) // aut
            orderings = factorial(p) // prod(factorial(x) for x in Counter(rr).values())
            counts[ds] += orbit * orderings
            yield rr, ds
    candidates = [target] if target else product(range(3, 7), repeat=t)
    for ds in candidates:
        if sum(ds) == 3*p and ds == tuple(sorted(ds, reverse=True)):
            if counts[ds] != ordered_count(ds):
                raise RuntimeError(('coverage', ds, counts[ds], ordered_count(ds)))


def check(t, p, target=None):
    """One bit per coloring up to a global permutation of the colors."""
    colorings = [(PERMS[0],) + q for q in product(PERMS, repeat=t-1)]
    allbits = (1 << len(colorings)) - 1

    def mask(v, a, k):
        return int(''.join(str(int(q[v][a] == k)) for q in colorings), 2)

    col = [[[mask(v, a, k) for k in range(3)] for a in range(3)] for v in range(t)]

    @cache
    def ok(i, j, k, a, b, c):
        forbidden = sum(col[i][a][x] & col[j][b][y] & col[k][c][z] for x, y, z in PERMS)
        return allbits ^ forbidden

    n = cases = 0
    for rr, ds in instances(t, p, target):
        n += 1
        before = [tuple(sum(v in r for r in rr[:i]) for v in row)
                  for i, row in enumerate(rr)]
        indices = [(*row, *index) for row, index in zip(rr, before)]
        for assignment in product(*(ports(d) for d in ds)):
            cases += 1
            live = allbits
            for i, j, k, x, y, z in indices:
                live &= ok(i, j, k, assignment[i][x], assignment[j][y], assignment[k][z])
            if not live:
                raise RuntimeError(('uncolorable', rr, assignment))
            # Read a surviving coloring directly, independently of the masks.
            q = colorings[len(colorings) - live.bit_length()]
            for i, j, k, x, y, z in indices:
                a = q[i][assignment[i][x]]
                b = q[j][assignment[j][y]]
                c = q[k][assignment[k][z]]
                if a != b and a != c and b != c:
                    raise RuntimeError(('bad coloring', rr, assignment, q))
    print(t, p, n, cases, flush=True)
    return cases


if __name__ == '__main__':
    count = 0
    if [len(ports(d)) for d in range(3, 7)] != [1, 9, 15, 15]:
        raise RuntimeError('port partitions')
    for t in range(3, 6):
        for p in range(3*t//2, 2*t+1):
            count += check(t, p)
    count += check(6, 9, (6, 6, 6, 3, 3, 3))
    count += check(7, 10, (6, 6, 6, 3, 3, 3, 3))
    print('Total:', count)
