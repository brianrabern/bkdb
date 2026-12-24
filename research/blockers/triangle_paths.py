"""Small witnesses for docs/TRIANGLE_SWITCHES.md. Run with assertions on."""
from collections import Counter
from itertools import permutations, product

COLORS = "012"
PERMS = tuple(map("".join, permutations(COLORS)))


def system(n, text):
    rows = [tuple((ord(s[i])-ord("A"), int(s[i+1])) for i in (0, 2, 4))
            for s in text.split()]
    assert all(len({g for g, _ in row}) == 3 for row in rows)
    assert all(0 <= g < n and 0 <= p < 3 for row in rows for g, p in row)
    assert max(Counter(e for row in rows for e in row).values()) <= 2
    assert defects(rows, (COLORS,)*n) == [0]
    return rows


def defects(rows, f):
    return [i for i, r in enumerate(rows) if len({f[g][p] for g, p in r}) == 3]


def switches(f):
    """Every simultaneous swap fixing a color on every nonempty subset."""
    for table in ("021", "210", "102"):
        exchange = str.maketrans(COLORS, table)
        for mask in range(1, 1 << len(f)):
            yield tuple(s.translate(exchange) if mask & (1 << i) else s
                        for i, s in enumerate(f))


def verify(rows, n, steps):
    f = (COLORS,)*n
    for i, g in enumerate(steps):
        assert g in switches(f)
        assert defects(rows, g) == ([0] if i+1 < len(steps) else [])
        f = g


def four():
    rows = system(4, "A0B1C2 D0A2C2 C1A0D0 B2D1A2 A1C0B0 B2C0D2 C1D1B0 A1B1D2")
    solutions = [f for f in product(PERMS, repeat=4) if not defects(rows, f)]
    assert len(solutions) == 150
    # The position of color z cannot stay unchanged everywhere outside
    # its own endpoint z of row 0. This rules out both turns there.
    for z in range(3):
        assert all(any(g != z and f[g][z] != str(z) for g in range(4))
                   for f in solutions)
    verify(rows, 4, [("012", "012", "102", "012"), ("012", "021", "102", "012")])
    print("Four triangles: all six endpoint turns blocked, two switches suffice.")


def five():
    rows = system(5, "A0B1C2 A0B1C1 A1B0C0 A2B2C1 A1C2D1 A2B0D0 B2D2E0 C0D0E1")
    # No normalization and no link graphs in this lower bound.
    count = 0
    for f in switches((COLORS,)*5):
        bad = defects(rows, f)
        assert bad
        if bad == [0]:
            count += 1
            assert all(defects(rows, g) for g in switches(f))
    assert count == 17
    verify(rows, 5, [("021", "012", "012", "012", "012"),
                     ("120", "102", "102", "012", "012"),
                     ("210", "102", "102", "012", "012")])
    print("Five triangles: no two switches suffice, three verified.")


def six():
    rows = system(6, "A0B1C2 C0A0D1 C1B1E0 A2B2D2 C0D0E1 A1E1C2 B0E0A2 A1B0C1 B2D2F0")
    for i in range(6):
        for p in PERMS:
            f = [COLORS]*6
            f[i] = p
            assert defects(rows, f)
    assert defects(rows, ("012", "012", "210", "012", "012", "012")) == [1, 4]
    verify(rows, 6, [("012", "012", "012", "102", "012", "012"),
                     ("012", "012", "210", "102", "012", "012")])
    print("Six triangles: every one-triangle recoloring fails, two switches suffice.")


if __name__ == "__main__":
    four()
    five()
    six()
