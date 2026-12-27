"""Construct and verify colorings for docs/PAIR_RANK.md.

Rows use (clique,port) pairs. Each port is used at most twice.
Failure of the optional greedy step is inconclusive.
"""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from two_bits import max_pack, matrices, paint, partition, rank, solve, validate

ORDERS = list(permutations(range(4)))


def check(rows, high):
    assert all(sorted(p) == list(range(4)) for p in high)
    low = []
    for row in rows:
        colors = {high[i][j] for i, j in row}
        assert len(colors) < 4
        low.append(min(set(range(4)) - colors))
    return high, low


def removable(rows):
    """Look for a pair with seven or eight common rows, or six aligned."""
    common = defaultdict(list)
    for row in rows:
        for (i, p), (j, q) in combinations(sorted(row), 2):
            common[i, j].append((p, q))
    for ij, edges in common.items():
        if len(edges) >= 7:
            return ij
        if len(edges) == 6:
            a, b = zip(*edges)
            if len(set(a)) == len(set(b)) == len(set(edges)):
                return ij
    return None


def gluing(rows, group, high):
    """Extend over one removed group. Prune as soon as a row is rainbow."""
    order = sorted(group)
    tests = [[] for i in order]
    for row in rows:
        last = max(j for j, i in enumerate(order) if i in dict(row))
        tests[last].append(row)

    def place(j):
        if j == len(order):
            return True
        for perm in ORDERS:
            high[order[j]] = perm
            if all(len({high[i][p] for i, p in row}) < 4 for row in tests[j]):
                if place(j+1):
                    return True
        return False

    assert place(0)


def private_center(rows, X):
    """Find a common private clique and four twins. Split each by a bit."""
    candidates = set.intersection(*(set(dict(rows[x])) for x in X))
    for i in sorted(candidates):
        if any(i in dict(r) for x, r in enumerate(rows) if x not in X):
            continue
        groups = defaultdict(list)
        for x in X:
            groups[tuple((j, p) for j, p in rows[x] if j != i)].append(dict(rows[x])[i])
        if not all(len(g) == 2 for g in groups.values()):
            continue
        for perm in ORDERS:
            if all((perm[a] ^ perm[b]) & 1 for a, b in groups.values()):
                return i, perm
    return None


def repair(rows, m, selected, X, trace):
    """Protect the exterior, then use odd parity or a repeated color."""
    X = set(X)
    T, _ = matrices(rows, m)
    swap = {i for i, k in selected if k == 0}
    labels = [[2*(p & 1)+(p >> 1) if i in swap else p for p in range(4)]
              for i in range(m)]

    def wide():
        return [T[x] | sum((labels[i][p] & 1) << (i+m) for i, p in row)
                for x, row in enumerate(rows)]

    W = wide()
    owner, _ = partition([T, W], maximal=True)
    ext = [[x for x, t in enumerate(owner) if x not in X and t == k] for k in range(2)]
    assert len(ext[0])+len(ext[1])+len(X) == len(rows)
    for k, A in enumerate((T, W)):
        assert rank(A[x] for x in X | set(ext[k])) == rank(A[x] for x in X)+len(ext[k])

    center = private_center(rows, X)
    if center:
        i, order = center
        labels[i] = order
        trace.append("split twins")
    W = wide()
    rhs = [sum((1 ^ (sum((labels[i][p] >> k) & 1 for i, p in row) & 1)) << x
               for x, row in enumerate(rows)) for k in range(2)]
    t = solve(T, rhs[0], ext[0])
    even = [x for x in sorted(X) if ((rhs[0] >> x) ^ (T[x] & t).bit_count()) & 1]
    use = ext[1] + even
    if rank(W[x] for x in use) == len(use):
        uv = solve(W, rhs[1], use)
        trace.append("adaptive parity")
    else:
        # A sufficient greedy test. Every accepted equation is kept.
        # Full outside rank is unnecessary here, since the right sides
        # of dependent equations may already agree.
        trace.append("repeated colors")
        base = {}

        def impose(v, bit):
            while v:
                j = v.bit_length()-1
                if j not in base:
                    base[j] = v, bit
                    return True
                w, c = base[j]
                v, bit = v ^ w, bit ^ c
            return bit == 0

        for x in ext[1]:
            assert impose(W[x], (rhs[1] >> x) & 1)
        for x in sorted(X):
            pairs = [[], []]
            for i, p in rows[x]:
                a, b = divmod(labels[i][p], 2)
                pairs[b ^ ((t >> i) & 1)].append(((1 << i) | (b << (i+m)), a))
            if len(pairs[0]) != 2:
                continue
            if not any(impose(v ^ w, a ^ b) for ((v, a), (w, b)) in pairs):
                return None
        uv = 0
        for j, (v, c) in sorted(base.items()):
            if ((v & uv).bit_count() ^ c) & 1:
                uv |= 1 << j
    high = [[p ^ ((t >> i) & 1) ^ (2 * (((uv >> i) ^ ((uv >> (i+m)) & p)) & 1))
             for p in labels[i]] for i in range(m)]
    return check(rows, high)


def color(rows, m, trace):
    validate(rows, m)
    active = sorted(set(tuple(sorted(row)) for row in rows))
    stack = []
    while active:
        support = Counter(tuple(i for i, p in row) for row in active)
        group = next((k for k, v in support.items() if v >= 6), None)
        group = group or removable(active)
        if not group:
            break
        trace.append("remove " + str(group))
        incident = [r for r in active if set(dict(r)).intersection(group)]
        stack.append((incident, group))
        active = [r for r in active if not set(dict(r)).intersection(group)]
    result = paint(active, m)
    if result is None:
        selected, obstruction = max_pack(active, m)
        if obstruction is None:
            swap = {i for i, k in selected if k == 0}
            relabeled = [[(i, 2*(p & 1)+(p >> 1) if i in swap else p) for i, p in row]
                         for row in active]
            high, low = paint(relabeled, m)
            for i in swap:
                high[i][1], high[i][2] = high[i][2], high[i][1]
            result = check(active, high)
        else:
            X, J = obstruction
            result = repair(active, m, selected, X, trace)
            if result is None:
                return None
    high, _ = result
    for incident, group in reversed(stack):
        gluing(incident, group, high)
    return check(rows, high)


def twin_rows(pattern):
    rows = []
    for k, (a, b) in enumerate(pattern):
        group = range(1,4) if k < 2 else range(4,7)
        for p in (a, b):
            rows.append([(0,p)] + [(i,k % 2) for i in group])
    return rows


def demo():
    triangle = [[(i,p) for i in range(6) if i//2 != t] for t in range(3) for p in range(4)]
    trace = []
    assert color(triangle, 6, trace)
    print("Six-clique example:", trace)
    cube = [[(i, p) for i in range(8) if (i & d).bit_count() % 2 == side]
            for k, d in enumerate([1,2,4,7]) for p in (k, k ^ 1) for side in range(2)]
    assert [rank(A) for A in matrices(cube, 8)] == [4, 10]
    trace = []
    assert color(cube, 8, trace)
    assert trace == ["repeated colors"]
    print("Cube:", trace)
    count = 0
    for pattern in product(combinations(range(4),2), repeat=4):
        if sorted(p for pair in pattern for p in pair) != [0,0,1,1,2,2,3,3]:
            continue
        rows = twin_rows(pattern)
        trace = []
        assert color(rows, 7, trace)
        assert trace == ["split twins","adaptive parity"]
        count += 1
    print("Four twin pairs:", count)
    # Force six rows shared in a 4-cycle and two isolated edges.
    # The chosen boundary forbids 0,0 on the first clique's leaves
    # and 1,1 on the second. Four cycle rows forbid the pair 01.
    allowed = [[p for p in ORDERS if p[2] != c and p[3] != c] for c in (0,1)]
    assert all(any({a[i], b[j]} == {0,1} for i in range(2) for j in range(2))
               for a, b in product(*allowed))
    print("Six shared boundary obstruction confirmed")


if __name__ == "__main__":
    demo()
