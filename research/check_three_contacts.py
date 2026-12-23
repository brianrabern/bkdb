"""Finite local checks for docs/THREE_CONTACTS.md. Run with Python 3."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product


def check_colours():
    # A bad cycle stays bad on every subset of its rows. Retain just
    # one row for each selected contact and each exceptional high present.
    # For one selected high, we can include the other by allowing four rows.
    colours = tuple(range(4))
    a, b = 4, 5
    pairs = list(permutations(colours, 2))
    rows = [r for r in combinations_with_replacement(range(6), 2)
            if r not in [(a, a), (b, b)]]
    masks = {}
    for row in rows:
        masks[row] = []
        for x, y in pairs:
            palette = colours + (x, y)
            masks[row].append(frozenset(palette[t] for t in row))

    checked = 0
    # Normalise selected ordinary colours to 0,1 or to 0 respectively.
    for required, limit in [({a, 0, 1}, 4), ({a, b, 0}, 3)]:
        for n in range(1, limit + 1):
            for sample in combinations_with_replacement(rows, n):
                seen = set().union(*sample)
                if not required <= seen:
                    continue
                bad = [(x, y) for i, (x, y) in enumerate(pairs)
                       if len(masks[sample[0]][i]) == 2
                       and all(masks[r][i] == masks[sample[0]][i] for r in sample)]
                assert len(bad) <= 3
                if limit == 4:
                    if b in seen:
                        assert len(bad) <= 2
                    else:
                        assert len({x for x, y in bad}) <= 1
                    # In the doubled-slot case the unselected high is fixed.
                    assert max(Counter(y for x, y in bad).values(), default=0) <= 1
                checked += 1
    return checked


def check_wings():
    # A group supplies at most two incidences on either wing.
    # Four named groups suffice for the conflict pairs. Fresh labels
    # account for all other groups meeting the eight incidences.
    checked = 0
    for p, q in [({0, 1}, {0, 1}), ({0, 1}, {0, 2}), ({0, 1}, {2, 3})]:
        # Only incidence counts in the named groups matter for testing
        # the dense case. Test the sparse choice on all labels separately.
        names = p | q
        dense = [w for w in combinations_with_replacement(sorted(names | {4}), 4)
                 if max(Counter(w).values()) <= 2
                 and all(sum(x in pair for x in w) >= 3 for pair in (p, q))]
        for left, right in product(dense, repeat=2):
            if p != q:
                assert len(p & q) == 1
                for w in (left, right):
                    assert sum(x in p & q for x in w) == 2
                    assert sum(x in p - q for x in w) == 1
            else:
                # Four positions in P remain. Enumerate uses by wing
                # and by the first cycle, allowing fewer than two uses.
                uses = [(l, r, c) for l, r, c in product(range(3), repeat=3)
                        if l + r + c <= 2]
                for pattern in combinations_with_replacement(uses, 4):
                    totals = tuple(map(sum, zip(*pattern)))
                    if totals[:2] != tuple(sum(x in p for x in w) for w in (left, right)):
                        continue
                    if sum(c > 0 for l, r, c in pattern) >= 2:
                        devoted = [(l, r) for l, r, c in pattern if l + r == 2]
                        assert totals == (3, 3, 2)
                        assert len(devoted) == 2 and all(map(sum, zip(*devoted)))
            checked += 1
    return checked


def check_sparse_choice():
    # Fix P = {0,1}. Outside P, the first wing can use at most four
    # labels. Up to relabelling, the second can use four more.
    def wings(n):
        for w in combinations_with_replacement(range(n), 4):
            if max(Counter(w).values()) <= 2:
                yield w

    checked = 0
    for left in wings(6):
        outside = [x for x in left if x >= 2]
        if len(outside) < 2:
            continue
        chosen = set(outside[:2])
        for right in wings(10):
            if sum(x not in chosen for x in right) < 2:
                assert any(right.count(x) >= 2 and left.count(x) <= 2 for x in chosen)
            checked += 1
    return checked


def check_triangle():
    """All upper bounds on forbidden injections in the five-condition case.

    Label t by 0. Include its conflict first. A binary condition uses a
    contact at both of its highs. Keep only the capacities used by the
    proof, without assuming any additional graph structure.
    """
    injections = list(permutations(range(4), 3))
    full = (1 << len(injections)) - 1
    events = []
    for i in range(3):
        for c in range(4):
            mask = sum(1 << k for k, p in enumerate(injections) if p[i] == c)
            events.append((i, int(i == 0), mask))
        for j in range(3):
            if i != j:
                for pair in combinations(range(4), 2):
                    mask = sum(1 << k for k, p in enumerate(injections)
                               if {p[i], p[j]} == set(pair))
                    events.append((i, int(0 in (i, j)), mask))
    # By colour symmetry y has colour 0.
    start = sum(1 << k for k, p in enumerate(injections) if p[0] == 0)
    states = {((1, 0, 0), 0, start)}
    for _ in range(4):
        nxt = set()
        for loads, used, mask in states:
            for i, cost, bad in events:
                if loads[i] < 2 and used + cost <= 2:
                    new = list(loads)
                    new[i] += 1
                    nxt.add((tuple(new), used + cost, mask | bad))
        states = nxt
    assert states and all(mask != full for loads, used, mask in states)
    return len(states), min(bin(full ^ mask).count("1") for loads, used, mask in states)


if __name__ == '__main__':
    print('Selected contact patterns:', check_colours())
    print('Sparse wing patterns:', check_sparse_choice())
    print('Dense wing patterns:', check_wings())
    count, survivors = check_triangle()
    print('Triangle states:', count, 'minimum surviving injections:', survivors)
