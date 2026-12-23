"""Local checks for STATIC_SHORT.md. No graph search or external packages."""

from itertools import combinations, combinations_with_replacement, permutations, product


def colour_permutations():
    # A link across a cut cannot forbid a diagonal cell in the initial colouring.
    colours = range(4)
    cells = list(permutations(colours, 2))
    perms = list(permutations(colours))
    minima = []
    for n in range(5):
        minima.append(min(sum(all(p[i] != j for i, j in links) for p in perms)
                          for links in combinations(cells, n)))
    assert minima == [24, 18, 12, 6, 4]
    moves = [p for p in perms if sum(i != x for i, x in enumerate(p)) == 2]
    assert all(sum(p[i] == j for p in moves) == 1 for i, j in cells)
    assert sum(p[0] != 0 for p in moves) == 3
    assert sum({p[0], p[1]} != {0, 1} for p in moves) == 4
    assert sum(p[:2] != (0, 1) for p in moves) == 5
    return minima


def projections():
    # p(N) >= -infinity in principle. The cut equation itself bounds it below.
    cuts = {1: set(), 2: set()}
    for j in cuts:
        for k in range(4, (10 + 8*j)//3 + 1):
            for i, weight, omitted in product(range(k+1), range(5), range(4)):
                twice_p = 3*k + i + weight + 8*omitted - 8*j
                if twice_p % 2 or (twice_p > 4 and twice_p != 10):
                    continue
                cuts[j].add((k, twice_p//2, omitted, i+weight))
    assert cuts[1] == {(4, 2, 0, 0), (4, 5, 0, 6), (5, 5, 0, 3), (6, 5, 0, 0)}
    assert {row for row in cuts[2] if row[0] >= 8} == {(8, 5, 0, 2)}
    # After ruling out fours in a one-edge Ore projection, h <= W.
    orders = set()
    for k, p, _, bill in cuts[1]:
        if p == 5:
            for h in range(2, min(4, bill)+1):
                n = 2*h + p - 2*k + 4
                if n >= 5 and n % 4 == 1:
                    orders.add((k, h, n))
    assert orders == {(4, 2, 5), (4, 4, 9), (5, 3, 5)}
    return sorted(orders)


def possible_groups():
    # An entry is (size, number of highs). Pure high fours contribute
    # no charge and can be added freely, so omit them.
    kinds = [(m, a) for m in range(1, 5) for a in range(1, m+1) if (m, a) != (4, 4)]
    profiles = set()
    for count in range(5):
        for groups in combinations_with_replacement(kinds, count):
            if sum(a for m, a in groups) % 2:
                continue
            s = sum(a for m, a in groups if m == 3)
            t = sum(a for m, a in groups if m < 3)
            d = sum(4-a for m, a in groups if m == 4)
            cost = sum(a*(4-m) for m, a in groups) + d
            for budget in (0, 2, 4):
                if cost > budget:
                    continue
                profiles.add((budget, t, s+d))
                if t == 2:
                    assert all(m == 2 for m, a in groups)
                if s+d == 4:
                    g = sum(m == 3 for m, a in groups)
                    # U is empty. Solve for the number of fours.
                    q = 6 - 4*s + 3*g
                    if q >= 0 and q % 4 == 0 and q//4 >= sum(m == 4 for m, a in groups):
                        assert (q//4, g, s, d) == (1, 2, 2, 2)
    assert profiles == {(0, 0, 0), (2, 0, 0), (2, 0, 2),
                        (4, 0, 0), (4, 0, 2), (4, 0, 4), (4, 1, 1), (4, 2, 0)}
    return sorted(profiles)


if __name__ == "__main__":
    print("Minimum surviving permutations with 0 to 4 links:", colour_permutations())
    print("One-edge Ore possibilities (cut, old highs, order):", projections())
    print("Group profiles (total charge, t, s+D):", possible_groups())
