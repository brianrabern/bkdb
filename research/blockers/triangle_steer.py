"""Nine triangles with three paths, three five-row obstructions and no small cut."""
from collections import Counter
from itertools import product

colors = range(3)
term, outer, control = "ABC", "PQR", "XYZ"
groups = term + outer + control
defect = tuple((term[i], i) for i in colors)
rows = []
for i in colors:
    j, k = (i+1) % 3, (i+2) % 3
    rows.append(((term[i], i), (outer[i], i), (control[i], i)))
    for a in (j, k):
        rows.append(((term[i], a), (outer[i], a), (control[i], j)))
        rows.append(((term[i], a), (outer[j], a), (control[i], k)))

def good(row, f):
    return len({f[g][p] for g, p in row}) < 3

def component(f, z, start):
    vertices = {start}
    while True:
        before = len(vertices)
        for row in rows:
            if sum(f[g][p] == z for g, p in row) == 1:
                ends = {g for g, p in row if f[g][p] != z}
                if vertices & ends:
                    vertices.update(ends)
        if len(vertices) == before:
            return vertices

def exchange(f, z, start):
    active = component(f, z, start)
    return {g: tuple(3-z-c if g in active and c != z else c for c in f[g])
            for g in groups}

assert max(Counter(u for row in [defect]+rows for u in row).values()) == 2
assert all(len({g for g, p in row}) == 3 for row in rows)
cuts = [dict(zip(groups, (False,)+b)) for b in product([False, True], repeat=8) if any(b)]
assert min(sum(len({cut[g] for g, p in row}) > 1 for row in rows) for cut in cuts) == 4
f = {g: tuple(colors) for g in groups}
assert not good(defect, f) and all(good(row, f) for row in rows)
for z in colors:
    u, v = term[(z+1) % 3], term[(z+2) % 3]
    assert v in component(f, z, u)
    for i in colors:
        if i != z:
            demands = [(g, p) for (a, x), _, (g, p) in rows if a == term[i] and x != z]
            assert sorted(demands) == [(control[i], p) for p in colors]
assert component(f, 1, 'Y') == {'Y'}
h = exchange(f, 1, 'Y')
assert not good(defect, h) and all(good(row, h) for row in rows)
assert 'C' not in component(h, 0, 'B')
out = exchange(h, 0, 'B')
assert all(good(row, out) for row in [defect]+rows)
print("15 retained rows, minimum cut 4, all terminal obstructions, repaired in 2 exchanges")
