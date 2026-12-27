"""Check the two-bit rank criterion and construct colorings on port data.

Rows are lists of four (clique, port) entries. Ports are numbered 0 to 3.
No packages required. See docs/TWO_BITS.md for the theorems.
"""
from collections import deque
from random import Random


def validate(rows, m=None):
    regular = m is None
    if regular:
        m = len(rows) // 2
        assert len(rows) == 2*m and m >= 4
    uses = [[0]*4 for _ in range(m)]
    for row in rows:
        assert len(row) == len({i for i, p in row}) == 4
        for i, p in row:
            assert 0 <= i < m and 0 <= p < 4
            uses[i][p] += 1
    assert all(k <= 2 for group in uses for k in group)
    if regular:
        assert uses == [[2]*4 for _ in range(m)]
    return m


def bits(x):
    while x:
        j = x.bit_length() - 1
        yield j
        x ^= 1 << j


def reduce_row(base, v):
    """Return residual vector and a bit mask of the basis elements used."""
    used = 0
    while v:
        j = v.bit_length() - 1
        if j not in base:
            break
        b, mask = base[j]
        v ^= b
        used ^= mask
    return v, used


def extend(base, v, x):
    v, used = reduce_row(base, v)
    if not v:
        return False
    base[v.bit_length()-1] = (v, used ^ (1 << x))
    return True


def rank(rows):
    base = {}
    for x, row in enumerate(rows):
        extend(base, row, x)
    return len(base)


def partition(matrices, maximal=False):
    """Partition common row indices into independent sets, one per matrix.

    On failure return a subset whose size exceeds the sum of its ranks.
    """
    n = len(matrices[0])
    base = [{} for _ in matrices]
    owner = [-1]*n
    witness = set()
    for x in range(n):
        queue = deque([x])
        pred = {x: None}
        while queue:
            y = queue.popleft()
            for k, matrix in enumerate(matrices):
                if owner[y] == k:
                    continue
                v, used = reduce_row(base[k], matrix[y])
                if v:
                    break
                for z in bits(used):
                    if z not in pred:
                        pred[z] = y
                        queue.append(z)
            else:
                continue
            if y == x:
                owner[x] = k
                assert extend(base[k], matrix[y], y)
            else:
                while y is not None:
                    owner[y], k = k, owner[y]
                    y = pred[y]
                base = [{} for _ in matrices]
                for j in range(x+1):
                    t = owner[j]
                    if t != -1:
                        assert extend(base[t], matrices[t][j], j)
            break
        else:
            assert len(pred) > sum(rank(A[j] for j in pred) for A in matrices)
            if not maximal:
                return None, set(pred)
            witness.update(pred)
    for k, A in enumerate(matrices):
        assert rank(A[x] for x in range(n) if owner[x] == k) == owner.count(k)
    if maximal:
        assert len(witness) - sum(rank(A[x] for x in witness) for A in matrices) == owner.count(-1)
    return owner, witness or None


def matrices(rows, m):
    T = [sum(1 << i for i, p in row) for row in rows]
    a = [sum((p >> 1) << i for i, p in row) for row in rows]
    b = [sum((p & 1) << i for i, p in row) for row in rows]
    B = [x | y << m | z << (2*m) for x, y, z in zip(T, a, b)]
    return T, B


def criterion(rows):
    """Give a packing certificate or an explicit rank obstruction X."""
    m = validate(rows)
    T, B = matrices(rows, m)
    # Two copies per low. A single spare place accounts for the +1.
    pack, bad = partition([T+T]*3+[B+B, [1]*(4*m)])
    if bad is None:
        return pack, None
    X = {j % (2*m) for j in bad}
    r = rank(T[j] for j in X)
    b = rank(B[j] for j in X)
    assert 2*len(X) >= 3*r + b + 2
    return None, (sorted(X), r, b)


def solve(A, rhs, indices):
    """Solve independent equations over F2 by elimination."""
    base = {}
    for i in indices:
        assert extend(base, A[i], i)
    x = 0
    for j, (v, mask) in sorted(base.items()):
        if ((x & v).bit_count() ^ (mask & rhs).bit_count()) & 1:
            x |= 1 << j
    return x


def paint(rows, m=None):
    """Try the displayed port labeling. A failure here is not a disproof."""
    m = validate(rows, m)
    T, _ = matrices(rows, m)
    W = [T[x] | sum((p & 1) << (i+m) for i, p in row)
         for x, row in enumerate(rows)]
    owner, _ = partition([T, W])
    if owner is None:
        return None
    rhs = [sum((1 ^ (sum((p >> k) & 1 for i, p in row) & 1)) << x
               for x, row in enumerate(rows)) for k in range(2)]
    t, uv = (solve(A, rhs[k], (x for x, c in enumerate(owner) if c == k))
             for k, A in enumerate((T, W)))
    high = [[p ^ ((t >> i) & 1) ^ (2 * (((uv >> i) ^ ((uv >> (i+m)) & p)) & 1))
             for p in range(4)] for i in range(m)]
    assert all(sorted(clique) == list(range(4)) for clique in high)
    low = []
    for row in rows:
        a, b, c, d = (high[i][p] for i, p in row)
        assert a ^ b ^ c ^ d
        low.append(min(set(range(4)) - {a,b,c,d}))
    assert all(low[x] != high[i][p] for x, row in enumerate(rows) for i, p in row)
    return high, low


def example(m, seed):
    """Seeded samples with prescribed degrees. Distribution is not uniform."""
    assert m >= 8
    rng = Random(seed)
    labels = [i for i in range(m) for _ in range(8)]
    rng.shuffle(labels)
    groups = [labels[x:x+4] for x in range(0, len(labels), 4)]
    for group in groups:
        while len(set(group)) != 4:
            j = next(j for j, i in enumerate(group) if i in group[:j])
            other = rng.choice(groups)
            k = rng.randrange(4)
            if group[j] not in other and other[k] not in group:
                group[j], other[k] = other[k], group[j]
    ports = [list(range(4))*2 for _ in range(m)]
    for P in ports:
        rng.shuffle(P)
    return [[(i, ports[i].pop()) for i in g] for g in groups]


def rearrange(rows):
    """Find a two-block certificate, or return an exact obstruction (X,J).

    Use the rank of the formal matrix via its row packing formula.
    The oracle only uses binary elimination. This fallback favors clarity
    over speed. The usual direct case requires just one partition.
    """
    direct = paint(rows)
    if direct is not None:
        return direct, None
    m = validate(rows)
    selected, obstruction = max_pack(rows, m)
    if obstruction is not None:
        return None, obstruction
    # Switch the two coordinates where the high-bit column was chosen.
    swap = {i for i, k in selected if k == 0}
    relabeled = [[(i, 2*(p & 1)+(p >> 1) if i in swap else p) for i, p in row]
                 for row in rows]
    high, low = paint(relabeled)
    for i in swap:
        high[i][1], high[i][2] = high[i][2], high[i][1]
    assert all(low[x] != high[i][p] for x, row in enumerate(rows) for i, p in row)
    return (high, low), None


def max_pack(rows, m):
    """Return the selected columns even on failure, for parity repair."""
    T, B = matrices(rows, m)

    def oracle(columns):
        mask = (1 << m)-1
        for i, k in columns:
            mask |= 1 << (i + (k+1)*m)
        W = [v & mask for v in B]
        owner, X = partition([T, W], maximal=True)
        return len(rows) - owner.count(-1), X

    reached, _ = oracle(set())
    selected = set()
    while reached < len(rows):
        used = {i for i, k in selected}
        pred = {(i, k): None for i in range(m) if i not in used for k in range(2)}
        queue = deque(pred)
        while queue:
            v = queue.popleft()
            if oracle(selected | {v})[0] > reached:
                while v is not None:
                    selected.add(v)
                    if pred[v] is None:
                        break
                    previous, old = pred[v]
                    selected.remove(old)
                    v = previous
                reached += 1
                assert oracle(selected)[0] == reached
                assert len(selected) == len({i for i, k in selected})
                break
            for old in sorted(selected):
                i, k = old
                w = (i, 1-k)
                if w not in pred and oracle((selected - {old}) | {v})[0] == reached:
                    pred[w] = (v, old)
                    queue.append(w)
        else:
            J = {i for i, k in pred}
            value, X = oracle({(i, k) for i in J for k in range(2)})
            assert value + m - len(J) == reached < len(rows)
            assert X is not None
            return selected, (sorted(X), sorted(J))

    return selected, None


def cyclic(m):
    """A connected family for which the initial labeling always fails."""
    assert m >= 5 and m % 2
    rows = [[] for _ in range(2*m)]
    for i in range(m):
        for k, j in enumerate((2, 1, 0, 3)):
            rows[(i-k) % m].append((i, k))
            rows[m+(i-j) % m].append((i, k))
    return rows


def demo():
    print("cliques   tested   rank certificate   direct coloring at first labeling")
    for m, count in [(8, 50), (20, 50), (56, 50), (100, 50), (250, 10), (500, 3)]:
        ok = colors = 0
        for seed in range(count):
            rows = example(m, seed)
            ok += criterion(rows)[0] is not None
            colors += paint(rows) is not None
        print(f"{m:7} {count:8} {ok:18} {colors:36}", flush=True)
    for m in (5, 7, 13, 31):
        rows = cyclic(m)
        assert paint(rows) is None and criterion(rows)[0] is not None
        assert rearrange(rows)[0] is not None
        print("rearranged cyclic example", m)
    # Identical rows in pairs. A direct coloring uses port p at every
    # occurrence of p, although the rank inequality fails.
    concentrated = [[(i, p) for i in range(4)] for p in range(4) for _ in range(2)]
    _, witness = criterion(concentrated)
    assert witness and paint(concentrated) is None
    assert rearrange(concentrated)[1] is not None
    print("concentrated witness (X, r, b)", witness)
    # No duplicate rows or bundles. Color all four ports in the same order.
    triangle = [[(i, p) for i in range(6) if i//2 != t]
                for t in range(3) for p in range(4)]
    assert len({tuple(row) for row in triangle}) == 12
    assert [rank(A) for A in matrices(triangle, 6)] == [2, 6]
    assert all(len({p for i, p in row}) == 1 for row in triangle)
    assert rearrange(triangle)[1] is not None
    print("six cliques, twelve distinct lows, ranks 2 and 6")


if __name__ == "__main__":
    demo()
