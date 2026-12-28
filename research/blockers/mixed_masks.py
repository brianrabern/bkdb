"""Recreate the local mask table and check two limits of the arguments.

Only the generated numbers occur in TriMasks.lean. The kernel checks
coverage and compatibility without assuming anything about this script.
Run from any directory with Python 3.10+ and assertions enabled.
"""
from itertools import combinations, permutations, product
from pathlib import Path

from ring_examples import A, B, check

TURNS = tuple(permutations(range(4), 3))


def table():
    # Bits 0 through 3 denote colors. A repeated color at a low end
    # makes the edge safe, so use zero for an invalid row.
    def possibilities(hits):
        for rest in range(16):
            if rest.bit_count() + sum(hits) != 3:
                continue
            row = []
            for p in TURNS:
                here = sum(1 << c for c, h in zip(p, hits) if h)
                row.append(0 if here & rest else here | rest)
            yield row

    db = {}
    for bits in product(range(2), repeat=6):
        key = sum((bits[i] + bits[i+3]) * 8**i for i in range(3))
        if key in (0, 0o222):
            continue
        for u, v in product(possibilities(bits[:3]), possibilities(bits[3:])):
            db.setdefault(key, set()).add(sum(1 << i for i in range(24) if u[i] == v[i] != 0))
    for key, masks in db.items():
        db[key] = {x for x in masks if not any(x != y and x | y == y for y in masks)}
    source = (Path(__file__).resolve().parents[2] / "proofs/bk9-core/TriMasks.lean").read_text()
    for key, masks in db.items():
        assert f"  | {key} => {sorted(masks)}\n" in source
    print(len(db), "contact patterns,", sum(map(len, db.values())), "maximal masks")


def complementary():
    # All three low edges connect complementary triples. No low vertex
    # is a common neighbor of a high triangle.
    edges = list(combinations(A, 2)) + list(combinations(B, 2))
    for i, a in enumerate(A):
        x = 6 + 2*i
        edges.append((x, x+1))
        edges.extend((x, z) for z in (*A, B[0]) if z != a)
        edges.extend((x+1, z) for z in (a, *B[1:]))
    check(12, edges, False)
    colors = set(range(4))
    for p, q in product(TURNS, repeat=2):
        f = p+q
        def available(x):
            return colors.difference(f[v] for u, v in edges if u == x and v < 6)
        extends = all(any(s != t for s in available(x) for t in available(x+1))
                      for x in range(6, 12, 2))
        assert extends == (set(p) != set(q))
    print("No common neighbor. The two missing colors must differ.")


def frozen():
    # Complete the three local constraints to a 3-connected graph with
    # four high triangles and six low edges. The second three edges
    # always extend for the displayed outside colors.
    triangles = [tuple(range(i, i+3)) for i in range(0, 12, 3)]
    pairs = []
    for i in range(3):
        a, b, c = (triangles[1+(i+j) % 3] for j in range(3))
        r = (i, a[0], b[1])
        pairs.append((r, r))
        pairs.append(((i, a[2], b[2]), (a[0], b[1], c[2])))
    edges = [e for q in triangles for e in combinations(q, 2)]
    for i, (s, t) in enumerate(pairs):
        x = 12+2*i
        edges.append((x, x+1))
        edges.extend((x, v) for v in s)
        edges.extend((x+1, v) for v in t)
        assert all(len(set(q).intersection(r)) <= 1 for q in triangles for r in (s, t))
    assert all(sum(i in e for e in edges) == (5 if i < 12 else 4) for i in range(24))
    for u, v in combinations(range(24), 2):
        left = set(range(24)).difference((u, v))
        seen = {min(left)}
        while True:
            new = {z for e in edges if seen.intersection(e) for z in e if z in left}
            if new <= seen:
                break
            seen.update(new)
        assert seen == left

    def works(p, outside, rows):
        f = p + outside
        def colors(r):
            return {f[v] for v in r}
        return all(len(colors(s)) != 3 or colors(s) != colors(t) for s, t in rows)

    fixed = (0, 1, 2)*3
    assert not any(works(p, fixed, pairs) for p in TURNS)
    assert all(works(p, fixed, pairs[1::2]) for p in TURNS)
    assert any(works(p, a + fixed[3:], pairs) for a, p in product(TURNS, repeat=2))
    print("24 vertices, 3-connected. Changing one outside triangle suffices.")


if __name__ == "__main__":
    table()
    complementary()
    frozen()
