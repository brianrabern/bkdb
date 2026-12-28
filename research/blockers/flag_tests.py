"""Exact homogeneous certificates for global and local low-component tests.

Each group reserves four indices. Local groups may have smaller widths. All computations
over the integers. Each monomial is a sorted tuple of position indices.
No specializations of the color labels or probabilistic zero tests.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import factorial, prod


def clean(f):
    return {m: n for m, n in f.items() if n}


@lru_cache(maxsize=100000)
def normal(m, widths=()):
    """Reduce by h_{i+1}(x_i,...,x_{w-1}) in each group of width w."""
    for j, x in enumerate(m):
        width = widths[x//4] if widths else 4
        d = x % 4 + 1
        assert d <= width
        if j+d <= len(m) and m[j+d-1] == x:
            out = Counter()
            for t in combinations_with_replacement(range(x, x+width+1-d), d):
                if t[-1] != x:
                    out.subtract(normal(tuple(sorted(m[:j]+t+m[j+d:])), widths))
            return clean(out)
    return {m: 1}


def reduce_poly(f, widths=()):
    out = Counter()
    for m, n in f.items():
        for t, w in normal(m, widths).items():
            out[t] += n*w
    return clean(out)


def multiply(f, g, widths=()):
    h = Counter()
    for x, a in f.items():
        for y, b in g.items():
            h[tuple(sorted(x+y))] += a*b
    return reduce_poly(h, widths)


def linear(a, b=()):
    f = Counter((x,) for x in a)
    f.subtract((x,) for x in b)
    return reduce_poly(f)


def tests(piece):
    """Each tuple in piece lists the contacts of one vertex of the low clique."""
    s = len(piece)
    assert 1 <= s <= 4 and all(len(set(a)) == len(a) == 5-s for a in piece)
    if s == 1:
        yield linear(piece[0])
        return
    for a, b in combinations(piece, 2):
        yield linear(a, b)
    if s in (2, 3):
        # Leading part of e_s(1 - sum of the pivot's contacts) up to sign.
        for a in piece:
            yield reduce_poly({m: 1 for m in combinations_with_replacement(sorted(a), s)})
    # For s=4 the complement at any pivot is already a singleton.


def options(piece):
    seen = set()
    for f in tests(piece):
        if not f:
            continue
        k = tuple(sorted(f.items()))
        if k[0][1] < 0:
            k = tuple((m, -n) for m, n in k)
        if k not in seen:
            seen.add(k)
            yield dict(k)


def certificate(pieces):
    """Return a witness and its nonzero normal form, or exhaust all choices."""
    return select([list(options(b)) for b in pieces])


def select(candidates, widths=()):
    candidates = sorted(candidates, key=len)

    def extend(i, f):
        if i == len(candidates):
            return [], f
        for j, g in enumerate(candidates[i]):
            h = multiply(f, g, widths)
            if h:
                ans = extend(i+1, h)
                if ans is not None:
                    return [j]+ans[0], ans[1]
        return None
    return extend(0, {(): 1})


def binomial(n, k):
    return prod(n-i for i in range(k)) // factorial(k)


def projected_tests(data, reindex, widths):
    """Leading terms in free variables only. A test that loses all terms
    of its stated degree is discarded, not assumed to remain nonzero."""
    palettes, residuals = data

    def project(a):
        return {reindex[i]: n for i,n in a.items() if i in reindex and n}

    for a in residuals:
        yield reduce_poly({(i,): n for i,n in project(a).items()}, widths)
    for d, y in palettes:
        a = project(y)
        if d == 3:
            a = {i:-n for i,n in a.items()}
            d = 1
        # On a cycle both the palette and its complement have size two.
        for sign in ((1,-1) if d == 2 else (1,)):
            f = {m: prod(binomial(sign*a[x], k) for x,k in Counter(m).items())
                 for m in combinations_with_replacement(sorted(a), d+1)}
            yield reduce_poly(clean(f), widths)


def local(sizes, pieces, chosen):
    """pieces are (blocks, contact lists), indexed as in agreement_scores.
    A certificate works independently of all outside colors. A None result
    concerns only the tests and elimination orders tried."""
    from agreement_scores import eliminate
    live = set(chosen)
    assert live
    reindex = {}
    widths = []
    for i,s in enumerate(sizes):
        group = [4*i+j for j in range(s) if 4*i+j in live]
        widths.append(4-s+len(group))
        for j,x in enumerate(group):
            reindex[x] = 4*i+j
    assert set(reindex)==live
    widths = tuple(widths)
    candidates = []
    for blocks, rows in pieces:
        if not any(live.intersection(row) for row in rows):
            continue
        fs = []
        for reverse in [False, True]:
            data = eliminate(blocks, rows, reverse)
            for f in projected_tests(data, reindex, widths):
                if f and f not in fs:
                    fs.append(f)
        if not fs:
            return None
        candidates.append(fs)
    return select(candidates, widths)


def sanity():
    from ring_examples import ROWS
    for q in (0, 4):
        for d in range(1, 5):
            assert not reduce_poly({m: 1 for m in combinations(range(q, q+4), d)})
        assert all(not normal((x,)*4) for x in range(q, q+4))
        top = tuple(q+i for i in range(4) for _ in range(i))
        assert normal(top) == {top: 1}
    # Neither the two complementary Ore pieces nor a repeated K5 can be served.
    ore = [((0, 4),)*3, ((0,), (0,), (4,), (4,))]
    assert certificate(ore) is None
    assert certificate([((0, 1, 2),)*2]) is None
    # All choices of the three cubic tests fail but linear tests succeed.
    rows = [tuple((x, y+4) for x, y in group) for group in ROWS]
    for choices in product(*[list(tests(b))[-3:] for b in rows]):
        assert not multiply(multiply(choices[0], choices[1]), choices[2])
    assert certificate(rows)
    # Two triangles joined by a bridge. The bridge palette is the
    # color of 4. The linear and quadratic tests vanish identically.
    bridge = ([(0,1,2),(2,3),(3,4,5)], [(0,4),(0,4),(0,),(8,),(8,4),(8,4)])
    from agreement_scores import direct, eliminate
    for rev in (False, True):
        forms = list(projected_tests(eliminate(*bridge,rev), {i:i for i in (0,4,8)}, (4,4,4)))
        assert any(forms) and all(len(m)==3 for f in forms for m in f)
    for x,y,z in product(range(4), repeat=3):
        assert direct(*bridge, {0:x,4:y,8:z}) == (x==y or y==z)
    assert local((1,1,1), [bridge], (0,4,8))
    print('Elementary relations, Ore, K5, 27 cubic failures and the cubic bridge checked.')


if __name__ == '__main__':
    sanity()
