"""Construct and check the two certificates in docs/SPARE.md (standard library)."""
from collections import defaultdict
from random import Random
from itertools import product, combinations
from two_bits import validate, partition, rank, matrices, solve, example
from pair_rank import check, twin_rows, removable


def forest(rows, m):
    """Choose one agreement per split row. A failure concerns this split only."""
    validate(rows, m)
    vectors, rhs = [[], []], [0, 0]
    split = []
    for x, row in enumerate(rows):
        if sum(p & 1 for _, p in row) != 2:
            continue
        for d in range(2):
            (u, a), (v, b) = [(i, p) for i, p in row if p & 1 == d]
            vectors[d].append((1 << u) | (1 << v))
            rhs[d] |= ((a ^ b) >> 1) << len(split)
        split.append(x)
    owner, bad = partition(vectors)
    if bad is not None:
        return None, [split[x] for x in sorted(bad)]
    z = [solve(vectors[d], rhs[d], (k for k, h in enumerate(owner) if h == d))
         for d in range(2)]
    high = [[p ^ (2*((z[p & 1] >> i) & 1)) for p in range(4)] for i in range(m)]
    for k, x in enumerate(split):
        assert len({high[i][p] for i, p in rows[x] if p & 1 == owner[k]}) == 1
    return check(rows, high), None


def grouped(rows, m):
    """Group by support and second bits. Allow two groups per clique."""
    validate(rows, m)
    groups = sorted({tuple(sorted((i, p & 1) for i, p in row)) for row in rows})
    at = defaultdict(list)
    for x, group in enumerate(groups):
        for i, _ in group:
            at[i].append(x)
    if any(len(a) > 2 for a in at.values()):
        return None
    # One spanning tree per component. Remove a leaf x, initialize it,
    # then root the remaining tree at its neighbor y.
    z = [0]*m
    seen = set()
    for start in range(len(groups)):
        if start in seen:
            continue
        seen.add(start)
        tree = defaultdict(list)
        queue = [start]
        for u in queue:
            for i, _ in groups[u]:
                for v in at[i]:
                    if v not in seen:
                        seen.add(v)
                        tree[u].append((v, i))
                        tree[v].append((u, i))
                        queue.append(v)
        x = queue[-1]
        for i, b in groups[x]:
            z[i] = b
        if not tree[x]:
            continue
        (y, link), = tree[x]
        order = [(y, x, link)]
        for u, parent, _ in order:
            order.extend((v, u, edge) for v, edge in tree[u] if v != parent)
        for u, _, edge in reversed(order):
            if sum(z[i] ^ b for i, b in groups[u]) % 2 == 0:
                z[edge] ^= 1
    assert all(sum(z[i] ^ b for i, b in group) in (0, 1, 3) for group in groups)
    high = [[p ^ t for p in range(4)] for t in z]
    return check(rows, high)


def rings(n):
    """n-cycle plus n/3 disjoint triangles. One clique per edge."""
    assert n >= 6 and n % 3 == 0
    rows = []
    for i in range(n):
        for a, b in product(range(2), repeat=2):
            rows.append([(i, 2*a), ((i-1) % n, 2*a+1),
                         (n+i, 2*b), (n+(i-n//3) % n, 2*b+1)])
    return rows


def demo():
    for n in (6, 9, 12, 30, 60, 99, 300):
        rows = rings(n)
        assert validate(rows) == 2*n and not removable(rows)
        r, b = map(rank, matrices(rows, 2*n))
        gap = len(rows)-r-b
        assert r == n-1 and gap == 2+n//3
        assert forest(rows, 2*n)[0] is None  # All rows split in this labeling.
        assert grouped(rows, 2*n)
        # Also exercise the forest solver on nontrivial splits of this family.
        for seed in range(10):
            rng = Random(seed)
            labels = [rng.sample(range(4), 4) for _ in range(2*n)]
            mixed = [[(i, labels[i][p]) for i,p in row] for row in rows]
            solved, _ = forest(mixed, 2*n)
            if solved is not None:
                high, _ = solved
                check(rows, [[high[i][q] for q in labels[i]] for i in range(2*n)])
                break
        assert solved is not None
        print(n, "groups, rank shortfall", gap, "both constructions verified")
    examples = [
        [[(i, p) for i in range(6) if i//2 != t] for t in range(3) for p in range(4)],
        [[(i, p) for i in range(8) if (i & d).bit_count() % 2 == side]
         for k, d in enumerate([1, 2, 4, 7]) for p in (k, k ^ 1) for side in range(2)]]
    for rows in examples:
        assert forest(rows, validate(rows))[0]
    count = 0
    for pattern in product(combinations(range(4), 2), repeat=4):
        if sorted(p for pair in pattern for p in pair) == [0,0,1,1,2,2,3,3]:
            assert forest(twin_rows(pattern), 7)[0]
            count += 1
    assert count == 90
    print("Six-clique and cube examples and all 90 twin patterns verified")
    for m in (8, 56, 100, 500):
        solved = sum(forest(example(m, seed), m)[0] is not None for seed in range(20))
        print(m, "cliques:", solved, "of 20 at first split")


if __name__ == "__main__":
    demo()
