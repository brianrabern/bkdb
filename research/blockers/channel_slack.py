"""Exact certificate for the three-use selector. See TRIANGLE_SLACK.md.

No solver needed. Run with --lean to print the Lean tables.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product
from pathlib import Path
import json
import sys

from triangle_channels import COLORS, candidates, fits, load, shapes, sites

PERMS = tuple(permutations(COLORS))


def families(pool, cap, used=()):
    """All feasible multisets, including the empty one. Each client
    consumes three slots. Recurse only on prefixes which fit."""
    yield used
    for i, client in enumerate(pool):
        a, b, m, t = client[:4]
        delta = Counter(((m, a), (m, b), (t, b)))
        if all(cap[k] + n <= 2 for k, n in delta.items()):
            yield from families(pool[i:], cap + delta, used + (client,))


def ordinary():
    for p in shapes(require_opposite=False):
        cap = Counter({(0, 0): 2, (0, 1): 2})
        for a, b, m, t in p:
            cap.update(((m, a), (m, b), (t, b)))
        for c in families(list(candidates(p)), cap):
            vertices = sorted({0} | {v for _, _, m, t in p for v in (m, t)})
            r = dict(zip(vertices, sites((p, c))))
            sent = [((2, a, b), r[m], r[t]) for a, b, m, t in p]
            received = [((1-x, a, b), r[m], r[t]) for a, b, m, t, x in c]
            yield tuple(r.values()), sent, received


def split():
    """Exceptional port 01,23 of colors 1,0 respectively.
    Vertices 0 through 3 cannot be used in either active color."""
    for a, c in [(0, 0), (0, 1)]:
        for b, f in product((0, 1), repeat=2):
            for seq in product(range(4, 8), repeat=4):
                u, v, r, s = seq
                if u == v or r == s or list(dict.fromkeys(seq)) != list(range(4, max(seq)+1)):
                    continue
                paths = ((a, b, u, v), (c, f, r, s))
                if not fits(paths):
                    continue
                edges = [[(0, 1, 1), (2, 3, 0)]] + [
                    [(0, m, x), (m, t, y)] for x, y, m, t in paths]
                cap = Counter((w, x) for row in edges for l, h, x in row for w in (l, h))
                if any(cap[m, 1-y] + cap[t, 1-y] > 1 for x, y, m, t in paths):
                    continue
                for j in range(4):
                    cap[j, 0] = cap[j, 1] = 2
                pool = []
                for x in (0, 1):
                    for m, t in permutations(range(max(seq)+1), 2):
                        if all(any(y == x and ((l in (m,t)) != (h in (m,t)))
                                   for l, h, y in row) for row in edges):
                            pool.extend((i, 2, m, t) for i in (2, x))
                yield max(len(q) for q in families(pool, cap))


@lru_cache(None)
def rename(record, pi):
    return tuple(tuple(sorted((k, pi[z], pi[a], pi[b]) for k, z, a, b in side))
                 for side in record)


@lru_cache(None)
def normal(record):
    return min(rename(record, pi) for pi in PERMS)


@lru_cache(None)
def names(edge):
    (z, a, b), u, v = edge
    return tuple(((pi[z], pi[a], pi[b]), rename(u, pi), rename(v, pi)) for pi in PERMS)


@lru_cache(None)
def key(edge):
    k, u, v = min(names(edge))
    return k, load(u[0]), load(v[0]), load(u[1]), load(v[1])


@lru_cache(None)
def compatible(u, v):
    a, b = u
    c, d = v
    missing = (Counter(b) + Counter(d)) - Counter(a) - Counter(c)
    return max(load(a + c + tuple(missing.elements()))) <= 2


def pairs(sent, received):
    by_kind = defaultdict(set)
    for e in received:
        for k, u, v in names(e):
            by_kind[k].add((u, v))
    for k, u, v in {min(names(e)) for e in sent}:
        for a, b in by_kind[k]:
            if compatible(u, a) and compatible(v, b):
                yield key((k, u, v)), key((k, a, b))


def groups(records):
    """Build pieces at one vertex. Extend while a request is unpaid,
    or while an unused supply may have to pay a request outside."""
    index = [defaultdict(list), defaultdict(list)]
    for t in {rename(r, pi) for r in records for pi in PERMS}:
        for i in (0, 1):
            for k in set(t[i]):
                index[i][k].append(t)

    @lru_cache(None)
    def visit(rs):
        supply = tuple(e for r in rs for e in r[0])
        have = Counter(e for e in supply if e[0] != 'D')
        want = Counter(e for r in rs for e in r[1])
        missing = want - have
        if max(load(supply + tuple(missing.elements()))) > 2:
            return
        if missing:
            choices = index[0][min(missing)]
        else:
            result.add(tuple(sorted(normal(r) for r in rs)))
            choices = {t for k in (have - want) for t in index[1][k]}
        for t in choices:
            visit(tuple(sorted(rs + (t,))))

    result = set()
    for r in records:
        visit((r,))
    return result


def check():
    profiles = list(ordinary())
    W = sorted({normal(r) for rs, _, _ in profiles for r in rs})
    sent = {e for _, es, _ in profiles for e in es}
    received = {e for _, _, es in profiles for e in es}
    S = sorted(set(map(key, sent)))
    T = sorted(set(map(key, received)))
    prices = json.loads(Path(__file__).with_name('channel_prices.json').read_text())
    w, s, t = [dict(zip(types, values, strict=True))
               for types, values in zip((W, S, T), prices, strict=True)]
    vertex = groups(W)
    links = set(pairs(sent, received))
    exceptional = list(split())
    if max(exceptional) > 3 or max(s.values()) > 0:
        raise ValueError('split capacity or unpaired path')
    local = [(len(c), [w[normal(r)] for r in rs] + [s[key(e)] for e in f] +
              [t[key(e)] for e in c]) for rs, f, c in profiles]
    grouped = [[w[r] for r in g] for g in vertex]
    matched = [[s[i], t[j]] for i, j in links]
    if any(sum(q) < 1000*n-2720 for n, q in local):
        raise ValueError('guard price')
    if any(sum(q) > 0 for q in grouped + matched):
        raise ValueError('vertex or pair price')
    print(len(profiles), 'profiles,', len(vertex), 'vertex groups,', len(links),
          'pairs,', len(exceptional), 'split shapes', file=sys.stderr)
    return local, grouped + matched + [[x] for x in s.values()]


def emit(local, external):
    """Each packed list is a sum which must be nonnegative.
    Omit zero terms, repetitions of whole tests and trivial tests."""
    def pack(terms):
        digits = sorted(x for x in terms if x)
        if len(digits) > 16 or any(abs(x) >= 4096 for x in digits):
            raise ValueError('encoding overflow')
        return sum((4096+x) << (13*i) for i, x in enumerate(digits))

    tests = {pack([2720 - 1000*n] + q) for n, q in local}
    tests.update(pack([-x for x in q]) for q in external)
    tests.discard(0)
    for i, batch in enumerate(range(0, len(tests), 200)):
        data = sorted(tests)[batch:batch+200]
        print(f'def part{i} : List Nat := [')
        print(',\n'.join('  '+str(data[j:j+5])[1:-1] for j in range(0, len(data), 5))+']')
    print('def parts : List (List Nat) := [' +
          ', '.join('part'+str(i) for i in range((len(tests)+199)//200))+']')


if __name__ == '__main__':
    tables = check()
    if '--lean' in sys.argv:
        emit(*tables)
