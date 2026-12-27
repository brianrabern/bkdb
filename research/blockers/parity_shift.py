"""Third option for the two-bit construction. See docs/PAIR_RANK.md.

Each row can request odd parity in either coordinate, or equality at
two ports by translating clique colors in the incidence kernel.
"""
from collections import deque
from itertools import combinations

from two_bits import extend, matrices, max_pack, reduce_row, solve, validate
from pair_rank import check


def representatives(options):
    """Shortest alternating paths for independent representatives over F2."""
    chosen = {}
    base = {}
    for x in range(len(options)):
        pred = {x: None}
        queue = deque([x])
        while queue:
            y = queue.popleft()
            for j, v in enumerate(options[y]):
                residual, mask = reduce_row(base, v)
                if residual:
                    break
                while mask:
                    k = mask.bit_length() - 1
                    mask ^= 1 << k
                    if k not in pred:
                        pred[k] = (y, j)
                        queue.append(k)
            else:
                continue
            if x == y:
                chosen[x] = j
                assert extend(base, v, x)
            else:
                while True:
                    chosen[y] = j
                    if pred[y] is None:
                        break
                    y, j = pred[y]
                base = {}
                for z, index in chosen.items():
                    assert extend(base, options[z][index], z)
            break
        else:
            return None
    return chosen


def shifted(rows, m, selected):
    """Use specified bit columns and find the partition into three jobs.

    Failure only concerns this labeling. Each successful coloring is
    checked against the original ports before it is returned.
    """
    validate(rows, m)
    T, _ = matrices(rows, m)
    swap = {i for i, k in selected if k == 0}
    labels = [[2*(p & 1)+(p >> 1) if i in swap else p for p in range(4)]
              for i in range(m)]
    W = [T[x] | sum((labels[i][p] & 1) << (i+m) for i,p in row)
         for x, row in enumerate(rows)]
    base = {}
    independent = []
    for x, v in enumerate(T):
        if extend(base, v, x):
            independent.append(v)

    def quotient(v):
        for j in sorted(base, reverse=True):
            if (v >> j) & 1:
                v ^= base[j][0]
        return v

    pairs = list(combinations(range(4), 2))
    options = []
    for x, row in enumerate(rows):
        diff = [quotient((1 << row[a][0]) ^ (1 << row[b][0])) for a,b in pairs]
        options.append([T[x], W[x] << m] + [v << (3*m) for v in diff])
    pick = representatives(options)
    if pick is None:
        return None
    rhs = [sum((1 ^ (sum((labels[i][p] >> k) & 1 for i,p in row) & 1)) << x
               for x, row in enumerate(rows)) for k in range(2)]
    t, uv = (solve(A, rhs[k], (x for x in pick if pick[x] == k))
             for k, A in enumerate((T, W)))
    high = [[p ^ ((t >> i) & 1) ^ (2 * (((uv >> i) ^ ((uv >> (i+m)) & p)) & 1))
             for p in labels[i]] for i in range(m)]
    equations = independent[:]
    targets = [0,0]
    for x, row in enumerate(rows):
        if pick[x] < 2:
            continue
        a,b = pairs[pick[x]-2]
        i,p = row[a]
        j,q = row[b]
        diff = high[i][p] ^ high[j][q]
        for k in range(2):
            targets[k] |= ((diff >> k) & 1) << len(equations)
        equations.append((1 << i) ^ (1 << j))
    shifts = [solve(equations, target, range(len(equations))) for target in targets]
    for i in range(m):
        delta = ((shifts[0] >> i) & 1) | (((shifts[1] >> i) & 1) << 1)
        high[i] = [v ^ delta for v in high[i]]
    for x,row in enumerate(rows):
        values = [high[i][p] for i,p in row]
        if pick[x] < 2:
            assert sum((c >> pick[x]) & 1 for c in values) % 2 == 1
        else:
            a,b = pairs[pick[x]-2]
            assert values[a] == values[b]
    return check(rows,high), sum(j >= 2 for j in pick.values())


def demo():
    from pair_rank import twin_rows
    cube = [[(i, p) for i in range(8) if (i & d).bit_count() % 2 == side]
            for k, d in enumerate([1,2,4,7]) for p in (k, k ^ 1) for side in range(2)]
    for m, rows in [(7,twin_rows([(0,1),(0,1),(2,3),(2,3)])),(8,cube)]:
        selected, witness = max_pack(rows,m)
        assert witness
        result, matches = shifted(rows,m,selected)
        print(f"{m} cliques, {len(rows)} lows, {matches} forced equalities")
        assert matches > 0


if __name__ == "__main__":
    demo()
